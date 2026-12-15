// SPDX-License-Identifier: MPL-2.0
// Probe for experiment E3, fourth run.  Not compiled here.  To rerun: append
// to crates/idaptik-core/tests/zigzag.rs in a scratch copy of
// catachresis-colloquium/idaptik at 885b7c7 (the head of its draft pull
// request #345), apply one fault, then
//   cargo test -p idaptik-core --test zigzag e4_probe -- --nocapture

// ---- E3 fourth run: probe (scratch copy only; not part of IDApTIK) ----
fn e4_outcome(seq: &[Act]) -> String {
    let seq = seq.to_vec();
    match std::panic::catch_unwind(move || {
        let r = run_acts(&seq);
        let log = serde_json::to_string(&r.log).unwrap();
        let state = serde_json::to_string(&r.sim.snapshot().state).unwrap();
        let d = log
            .bytes()
            .chain(state.bytes())
            .chain([u8::from(r.sim.is_paused())])
            .fold(0xcbf29ce484222325u64, |h, b| (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3));
        format!("{d:016x}")
    }) {
        Ok(d) => d,
        Err(p) => {
            let msg = p.downcast_ref::<String>().cloned().unwrap_or_default();
            let owners = msg.split("owned by ").nth(1).and_then(|s| s.split(':').next()).unwrap_or("?");
            format!("INVARIANT{}", owners.replace(' ', ""))
        }
    }
}

fn e4_name(seq: &[Act]) -> String {
    seq.iter().map(|a| format!("{a:?}")).collect::<Vec<_>>().join(",")
}

#[test]
fn e4_probe() {
    std::panic::set_hook(Box::new(|_| {}));
    for seq in all_act_sequences() {
        println!("E4 {} {}", e4_name(&seq), e4_outcome(&seq));
    }
    // T5: pairs the write-only declaration calls independent: snap with
    // each ticking action. Both orders, after every prefix up to depth 3.
    let ticking = [Act::Pause, Act::Resume, Act::Camera, Act::Pivot, Act::Move, Act::Crisis];
    let mut prefixes: Vec<Vec<Act>> = vec![Vec::new()];
    let mut frontier = prefixes.clone();
    for _ in 0..3 {
        frontier = frontier
            .into_iter()
            .flat_map(|s| ACTS.iter().map(move |a| { let mut t = s.clone(); t.push(*a); t }))
            .collect();
        prefixes.extend(frontier.clone());
    }
    let mut total = 0u32;
    let mut differ: std::collections::BTreeMap<String, u32> = std::collections::BTreeMap::new();
    for p in &prefixes {
        for x in ticking {
            let mut ab = p.clone(); ab.push(Act::Snap); ab.push(x);
            let mut ba = p.clone(); ba.push(x); ba.push(Act::Snap);
            total += 1;
            if e4_outcome(&ab) != e4_outcome(&ba) {
                *differ.entry(format!("{x:?}")).or_default() += 1;
            }
        }
    }
    println!("E4T5 instances {total} prefixes {} not-commuting {:?}", prefixes.len(), differ);
}
