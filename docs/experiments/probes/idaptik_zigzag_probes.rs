// SPDX-License-Identifier: MPL-2.0
// Probes for experiments E1, E2 and E2b.  Not compiled here.  To rerun:
// append this file to crates/idaptik-core/tests/zigzag.rs in a scratch
// copy of catachresis-colloquium/idaptik at 012c8ab, then
//   cargo test -p idaptik-core --test zigzag -- --nocapture
// It uses that file's own route, step_aspect, run_route and Runner.

// ---- E1 probe (scratch copy only; not part of IDApTIK) ----
#[test]
fn e1_single_route_saturation_probe() {
    let mut full = 0;
    let mut hist = std::collections::BTreeMap::new();
    let mut first_full = None;
    for seed in 0..64u64 {
        let (_, pairs) = run_route(seed, true);
        *hist.entry(pairs.len()).or_insert(0u32) += 1;
        if pairs.len() == 15 {
            full += 1;
            if first_full.is_none() { first_full = Some(seed); }
        }
    }
    println!("E1: seeds scoring 15/15 alone: {full} of 64; first: {first_full:?}; histogram {hist:?}");
    // The there-and-back plan: is the metric computed from the plan alone?
    let plan = [Aspect::Security, Aspect::Network, Aspect::Sim, Aspect::Ai, Aspect::Persistence, Aspect::Ui,
                Aspect::Persistence, Aspect::Ai, Aspect::Sim, Aspect::Network, Aspect::Security];
    let mut n = 0;
    for a in ASPECTS { for b in ASPECTS { if a < b && plan.contains(&a) && plan.contains(&b) { n += 1; } } }
    println!("E1: there-and-back plan scores {n}/15 under the same formula");
    // How many planned steps actually execute before the sim ends?
    let mut ended_early = 0;
    for seed in 0..64u64 {
        let steps = route(seed, 24);
        let mut r = Runner::standard();
        let mut last_phase = 0u8;
        let mut executed = 0;
        for aspect in &steps {
            for tick in 0..30u64 {
                step_aspect(&mut r, *aspect, tick, true);
                assert_invariants(&r, &mut last_phase);
                if r.sim.is_ended() { break; }
            }
            executed += 1;
            if r.sim.is_ended() { break; }
        }
        if executed < steps.len() { ended_early += 1; }
    }
    println!("E1: routes whose sim ended before all 24 planned steps ran: {ended_early} of 64");
}

// ---- E2 probe: mined write sets (scratch copy only; not part of IDApTIK) ----
fn state_json(r: &Runner) -> serde_json::Map<String, serde_json::Value> {
    match serde_json::to_value(&r.sim.snapshot().state).unwrap() {
        serde_json::Value::Object(m) => m,
        _ => panic!("state is not an object"),
    }
}

fn changed(a: &serde_json::Map<String, serde_json::Value>, b: &serde_json::Map<String, serde_json::Value>) -> Vec<String> {
    let mut out = Vec::new();
    for (k, v) in a { if b.get(k) != Some(v) { out.push(k.clone()); } }
    for k in b.keys() { if !a.contains_key(k) { out.push(k.clone()); } }
    out
}

#[test]
fn e2_mined_write_sets_probe() {
    use std::collections::{BTreeMap, BTreeSet};
    // Baseline: fields that change under idle ticks, no commands at all.
    let mut idle: BTreeSet<String> = BTreeSet::new();
    let mut all_keys: BTreeSet<String> = BTreeSet::new();
    {
        let mut r = Runner::standard();
        for _ in 0..720 {
            let before = state_json(&r);
            all_keys.extend(before.keys().cloned());
            r.step(&[]);
            idle.extend(changed(&before, &state_json(&r)));
            if r.sim.is_ended() { break; }
        }
    }
    let mut writes: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut ticks: BTreeMap<String, u64> = BTreeMap::new();
    for seed in 0..64u64 {
        let steps = route(seed, 24);
        let mut r = Runner::standard();
        'route: for aspect in &steps {
            for tick in 0..30u64 {
                let before = state_json(&r);
                all_keys.extend(before.keys().cloned());
                step_aspect(&mut r, *aspect, tick, true);
                let name = format!("{aspect:?}");
                writes.entry(name.clone()).or_default().extend(changed(&before, &state_json(&r)));
                *ticks.entry(name).or_default() += 1;
                if r.sim.is_ended() { break 'route; }
            }
        }
    }
    println!("E2: state fields: {} : {:?}", all_keys.len(), all_keys);
    println!("E2: idle writes {} : {:?}", idle.len(), idle);
    for (a, w) in &writes {
        let extra: Vec<_> = w.difference(&idle).collect();
        println!("E2: {a}: ticks {} writes {} of {}; beyond idle: {:?}", ticks[a], w.len(), all_keys.len(), extra);
    }
    let inv: BTreeSet<String> = ["bandwidth","alert","support","isolation","player","billy","t","phase","ended"].iter().map(|s| s.to_string()).collect();
    println!("E2: invariant read set: {:?}", inv);
    for (a, w) in &writes {
        let hit: Vec<_> = w.intersection(&inv).collect();
        println!("E2: {a} writes into invariant read set: {} of {}: {:?}", hit.len(), inv.len(), hit);
    }
}

// ---- E2b probe: counterfactual write sets (scratch copy only) ----
// For each tick: fork the sim from a snapshot, run the fork with no
// commands, run the original with the aspect's commands, and diff the two
// resulting states.  The diff is what the aspect's step caused.
fn fork(r: &Runner) -> Runner {
    let snap = r.sim.snapshot();
    let def = snap.definition.clone();
    Runner { sim: GhostLobbySim::restore(def, snap).expect("fork restores"), held: r.held.clone(), log: Vec::new() }
}

#[test]
fn e2b_counterfactual_write_sets_probe() {
    use std::collections::{BTreeMap, BTreeSet};
    let mut writes: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut ticks = 0u64;
    let mut instrument_noise = 0u64; // control: two forks, both idle, must agree
    for seed in 0..64u64 {
        let steps = route(seed, 24);
        let mut r = Runner::standard();
        'route: for aspect in &steps {
            for tick in 0..30u64 {
                let mut twin = fork(&r);
                let mut twin2 = fork(&r);
                twin.step(&[]);
                twin2.step(&[]);
                if !changed(&state_json(&twin), &state_json(&twin2)).is_empty() { instrument_noise += 1; }
                step_aspect(&mut r, *aspect, tick, true);
                let d = changed(&state_json(&twin), &state_json(&r));
                writes.entry(format!("{aspect:?}")).or_default().extend(d);
                ticks += 1;
                if r.sim.is_ended() { break 'route; }
            }
        }
    }
    println!("E2b: ticks {ticks}; control (two idle forks disagree): {instrument_noise}");
    let inv: BTreeSet<String> = ["bandwidth","alert","support","isolation","player","billy","t","phase","ended"].iter().map(|s| s.to_string()).collect();
    for (a, w) in &writes {
        let hit: Vec<_> = w.intersection(&inv).collect();
        println!("E2b: {a}: causes {} fields {:?}; in invariant read set: {:?}", w.len(), w, hit);
    }
    let names: Vec<_> = writes.keys().cloned().collect();
    for i in 0..names.len() { for j in (i+1)..names.len() {
        let common: Vec<_> = writes[&names[i]].intersection(&writes[&names[j]]).collect();
        println!("E2b: overlap {} x {}: {} {:?}", names[i], names[j], common.len(), common);
    }}
}
