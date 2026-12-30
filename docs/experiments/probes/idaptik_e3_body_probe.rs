// SPDX-License-Identifier: MPL-2.0
// Probe for docs/experiments/E3-body-rules.adoc. Appended to a scratch copy
// of IDApTIK's crates/idaptik-core/tests/zigzag.rs at 2a45dde; never committed
// there.
// ---- E3 tenth run: probe (scratch copy only; not part of IDApTIK) ----
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
// frozen ticks; player airborne; guard speed grew; a body within 12px of a
// closed door; guard mode links
static E10_COUNTS: [AtomicUsize; 5] = [
    AtomicUsize::new(0), AtomicUsize::new(0), AtomicUsize::new(0),
    AtomicUsize::new(0), AtomicUsize::new(0),
];

fn e10_note(t: &BodyTrans, now: &BodyBefore) {
    if !t.clock_moved { E10_COUNTS[0].fetch_add(1, Relaxed); }
    if t.clock_moved && t.on_floor && !t.grounded { E10_COUNTS[1].fetch_add(1, Relaxed); }
    if t.speed_after > t.speed_before + EPS { E10_COUNTS[2].fetch_add(1, Relaxed); }
    if now.doors.iter().any(|(x, closed)| *closed && ((now.player_centre - x).abs() <= 12.0 || (now.guard_centre - x).abs() <= 12.0)) {
        E10_COUNTS[3].fetch_add(1, Relaxed);
    }
    E10_COUNTS[4].fetch_add(t.mode_links.len(), Relaxed);
}

fn e10_owners(p: Box<dyn std::any::Any + Send>) -> String {
    let msg = p
        .downcast_ref::<String>()
        .cloned()
        .or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()))
        .unwrap_or_default();
    if !msg.contains("owned by ") {
        return format!("CRASH_{}", msg.chars().take(50).collect::<String>().replace(char::is_whitespace, "_"));
    }
    let owners = msg.split("owned by ").nth(1).and_then(|s| s.split(':').next()).unwrap_or("?");
    let what = if msg.contains("BodyTrans") {
        "body"
    } else if msg.contains("PauseTrans") {
        "command"
    } else if msg.contains("CdTrans") {
        "cd"
    } else if msg.contains("Trans {") {
        "meter"
    } else {
        "state"
    };
    format!("INVARIANT{}/{what}", owners.replace(' ', ""))
}

fn e10_hash(bytes: impl Iterator<Item = u8>) -> String {
    let d = bytes.fold(0xcbf29ce484222325u64, |h, b| (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3));
    format!("{d:016x}")
}

fn e10_digest(r: &Runner) -> String {
    let log = serde_json::to_string(&r.log).unwrap();
    let snap = r.sim.snapshot();
    let state = serde_json::to_string(&snap.state).unwrap();
    e10_hash(log.bytes().chain(state.bytes()).chain([u8::from(r.sim.is_paused())]).chain(snap.tick.to_le_bytes()))
}

fn e10_run(name: &str, f: impl FnOnce() -> String + std::panic::UnwindSafe) {
    let out = match std::panic::catch_unwind(f) {
        Ok(d) => d,
        Err(p) => e10_owners(p),
    };
    println!("E10 {name} {out}");
}

#[test]
fn e10_probe() {
    std::panic::set_hook(Box::new(|_| {}));
    let c = |i: usize| E10_COUNTS[i].swap(0, Relaxed);
    let line = |what: &str| {
        println!("E10C {what} frozen {} airborne {} guard-speeding-up {} near-closed-door {} mode-links {}", c(0), c(1), c(2), c(3), c(4))
    };
    for seq in all_act_sequences() {
        let name = seq.iter().map(|a| format!("{a:?}")).collect::<Vec<_>>().join(",");
        e10_run(&format!("S:{name}"), move || e10_digest(&run_acts(&seq)));
    }
    line("sequences");
    for seed in 0..64u64 {
        e10_run(&format!("R:{seed}"), move || {
            let (log, _, _) = run_route_full(seed, true);
            e10_hash(log.bytes())
        });
    }
    line("routes");
    e10_run("L:long", || {
        let mut r = Runner::standard();
        r.step(&[Command::Pivot { target: PivotTarget::Bridge }]);
        let mut watch = MeterWatch::start(&r);
        let mut last_phase = 0u8;
        for _ in 0..6000 {
            if r.sim.is_ended() { break; }
            r.step(&[Command::Uplink { kind: ActionKind::Camera }]);
            assert_invariants(&r, &mut last_phase);
            watch.check(&r, None);
        }
        e10_digest(&r)
    });
    line("long");
    e10_run("L:walk", || {
        let mut r = Runner::standard();
        r.step(&[Command::Pivot { target: PivotTarget::Bridge }]);
        let mut watch = MeterWatch::start(&r);
        let mut last_phase = 0u8;
        for tick in 0..6000u32 {
            if r.sim.is_ended() { break; }
            let mut cmds = vec![Command::SetButton { button: Button::Right, down: true }];
            if tick % 40 == 0 { cmds.push(Command::Jump); }
            if tick % 55 == 0 { cmds.push(Command::Interact); }
            r.step(&cmds);
            assert_invariants(&r, &mut last_phase);
            watch.check(&r, None);
        }
        e10_digest(&r)
    });
    line("walk");
}
