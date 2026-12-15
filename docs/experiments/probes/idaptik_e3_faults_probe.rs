// SPDX-License-Identifier: MPL-2.0
// Probe for experiment E3, second attempt.  Not compiled here.  To rerun:
// append to crates/idaptik-core/tests/zigzag.rs in a scratch copy of
// catachresis-colloquium/idaptik at 7f20c06 (the head of its PR #342), apply
// one fault from docs/experiments/E3-hand-written-faults.adoc, then
//   cargo test -p idaptik-core --test zigzag e3b_probe -- --nocapture

// ---- E3 second attempt: probe (scratch copy only; not part of IDApTIK) ----
fn e3_digest(r: &Runner) -> String {
    let log = serde_json::to_string(&r.log).unwrap();
    let state = serde_json::to_string(&r.sim.snapshot().state).unwrap();
    let d = log
        .bytes()
        .chain(state.bytes())
        .fold(0xcbf29ce484222325u64, |h, b| (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3));
    format!("{d:016x}")
}

fn e3_steps(steps: &[Aspect]) -> String {
    let mut r = Runner::standard();
    let mut last_phase = 0u8;
    for aspect in steps {
        for tick in 0..30u64 {
            step_aspect(&mut r, *aspect, tick, true);
            assert_invariants(&r, &mut last_phase);
            if r.sim.is_ended() {
                return e3_digest(&r);
            }
        }
    }
    e3_digest(&r)
}

fn e3_show(tag: &str, f: impl FnOnce() -> String + std::panic::UnwindSafe) {
    match std::panic::catch_unwind(f) {
        Ok(d) => println!("{tag} {d}"),
        Err(p) => {
            let msg = p.downcast_ref::<String>().cloned().unwrap_or_default();
            let owners = msg.split("owned by ").nth(1).and_then(|s| s.split(':').next()).unwrap_or("?");
            println!("{tag} INVARIANT{}", owners.replace(' ', ""));
        }
    }
}

#[test]
fn e3b_probe() {
    use idaptik_core::scenario::common::FailReason;
    std::panic::set_hook(Box::new(|_| {}));
    // --- control scripts: written to reach each fault directly ---
    e3_show("E3C uplink", || e3_steps(&[Aspect::Security; 8]));
    e3_show("E3C pause", || e3_steps(&[Aspect::Ui, Aspect::Sim, Aspect::Sim]));
    e3_show("E3C idle", || {
        e3_steps(&[Aspect::Security, Aspect::Sim, Aspect::Sim, Aspect::Sim, Aspect::Sim, Aspect::Sim, Aspect::Sim])
    });
    e3_show("E3C pause_restore", || {
        let mut r = Runner::standard();
        let mut last = 0u8;
        r.step(&[Command::Pause { on: true }]);
        assert_invariants(&r, &mut last);
        let snap = r.sim.snapshot();
        let def = snap.definition.clone();
        r.sim = GhostLobbySim::restore(def, snap).expect("restores");
        for _ in 0..30 {
            r.step(&[]);
            assert_invariants(&r, &mut last);
        }
        e3_digest(&r)
    });
    e3_show("E3C end", || {
        let mut r = Runner::standard();
        let mut last = 0u8;
        r.step(&[Command::ForceCrisis]);
        assert_invariants(&r, &mut last);
        for _ in 0..10 {
            r.step(&[]);
            assert_invariants(&r, &mut last);
        }
        r.step(&[Command::ForceFail { reason: FailReason::Caught }]);
        assert_invariants(&r, &mut last);
        r.step(&[Command::ForceCrisis]);
        assert_invariants(&r, &mut last);
        for _ in 0..5 {
            r.step(&[]);
            assert_invariants(&r, &mut last);
        }
        e3_digest(&r)
    });
    // --- single-aspect routes, for classifying faults afterwards ---
    for a in ASPECTS {
        e3_show(&format!("E3S {a:?}"), move || e3_steps(&[a; 24]));
    }
    // --- generators at equal budget ---
    let five = [Aspect::Security, Aspect::Network, Aspect::Sim, Aspect::Ai, Aspect::Ui];
    for (name, pool) in [("uniform6", ASPECTS.to_vec()), ("causal5", five.to_vec())] {
        for seed in 0..256u64 {
            let mut g = RouteGen(seed ^ 0x5a49_475a_4147_0001);
            let steps: Vec<Aspect> = (0..24).map(|_| pool[(g.next() % pool.len() as u64) as usize]).collect();
            e3_show(&format!("E3R {name} {seed}"), move || e3_steps(&steps));
        }
    }
}
