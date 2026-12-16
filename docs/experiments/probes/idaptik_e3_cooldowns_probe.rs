// SPDX-License-Identifier: MPL-2.0
// Probe for docs/experiments/E3-cooldowns.adoc. Not compiled here. Appended
// to a scratch copy of IDApTIK's crates/idaptik-core/tests/zigzag.rs (the
// harness of IDApTIK PR 356 on main 058d03b); never committed there. It also
// needs a few lines in MeterWatch::observe that count reach into E6_COUNTS.
// ---- E3 sixth run: probe (scratch copy only; not part of IDApTIK) ----
static E6_COUNTS: [std::sync::atomic::AtomicUsize; 3] = [
    std::sync::atomic::AtomicUsize::new(0),
    std::sync::atomic::AtomicUsize::new(0),
    std::sync::atomic::AtomicUsize::new(0),
];

fn e6_owners(p: Box<dyn std::any::Any + Send>) -> String {
    let msg = p
        .downcast_ref::<String>()
        .cloned()
        .or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()))
        .unwrap_or_default();
    let owners = msg
        .split("owned by ")
        .nth(1)
        .and_then(|s| s.split(':').next())
        .unwrap_or("?");
    let what = if msg.contains("CdTrans") { "cd" } else if msg.contains("Trans {") { "meter" } else { "state" };
    format!("INVARIANT{}/{what}", owners.replace(' ', ""))
}

fn e6_hash(bytes: impl Iterator<Item = u8>) -> String {
    let d = bytes.fold(0xcbf29ce484222325u64, |h, b| {
        (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3)
    });
    format!("{d:016x}")
}

fn e6_digest(r: &Runner) -> String {
    let log = serde_json::to_string(&r.log).unwrap();
    let state = serde_json::to_string(&r.sim.snapshot().state).unwrap();
    e6_hash(log.bytes().chain(state.bytes()).chain([u8::from(r.sim.is_paused())]))
}

fn e6_seq(seq: &[Act]) -> String {
    let seq = seq.to_vec();
    match std::panic::catch_unwind(move || e6_digest(&run_acts(&seq))) {
        Ok(d) => d,
        Err(p) => e6_owners(p),
    }
}

fn e6_route(seed: u64) -> String {
    match std::panic::catch_unwind(move || {
        let (log, _, _) = run_route_full(seed, true);
        e6_hash(log.bytes())
    }) {
        Ok(d) => d,
        Err(p) => e6_owners(p),
    }
}

fn e6_long() -> String {
    match std::panic::catch_unwind(|| {
        let mut r = Runner::standard();
        r.step(&[Command::Pivot { target: PivotTarget::Bridge }]);
        let mut watch = MeterWatch::start(&r);
        for _ in 0..6000 {
            if r.sim.is_ended() {
                break;
            }
            r.step(&[Command::Uplink { kind: ActionKind::Camera }]);
            watch.check(&r);
        }
        format!("clock {:.3} {}", r.sim.state().t, e6_digest(&r))
    }) {
        Ok(d) => d,
        Err(p) => e6_owners(p),
    }
}

#[test]
fn e6_probe() {
    std::panic::set_hook(Box::new(|_| {}));
    let c = |i: usize| E6_COUNTS[i].swap(0, std::sync::atomic::Ordering::Relaxed);
    for seq in all_act_sequences() {
        let name = seq.iter().map(|a| format!("{a:?}")).collect::<Vec<_>>().join(",");
        println!("E6S {name} {}", e6_seq(&seq));
    }
    println!("E6C sequences accepted {} counting {} cooldown-denials {}", c(0), c(1), c(2));
    for seed in 0..64u64 {
        println!("E6R {seed} {}", e6_route(seed));
    }
    println!("E6C routes accepted {} counting {} cooldown-denials {}", c(0), c(1), c(2));
    println!("E6L {}", e6_long());
    println!("E6C long accepted {} counting {} cooldown-denials {}", c(0), c(1), c(2));
}
