// SPDX-License-Identifier: MPL-2.0
// Probe for docs/experiments/E3-blind-faults.adoc. Not compiled here. The
// seventh run's probe with one change: a panic that names no owner is
// reported as CRASH. Appended to a scratch copy of the harness at IDApTIK
// 6fc3a24, with the same three hooks as the seventh run's probe.
// ---- E3 seventh run: probe (scratch copy only; not part of IDApTIK) ----
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};
static E8_FORCE: AtomicBool = AtomicBool::new(false);
// resumes of a paused run; force-crisis on a running non-quiet run;
// links quiet->crisis, crisis->result, quiet->result, other
static E8_COUNTS: [AtomicUsize; 6] = [
    AtomicUsize::new(0), AtomicUsize::new(0), AtomicUsize::new(0),
    AtomicUsize::new(0), AtomicUsize::new(0), AtomicUsize::new(0),
];

fn e8_note(p: &PauseTrans, q: &PhaseTrans) {
    if p.command == Some(false) && p.paused_before {
        E8_COUNTS[0].fetch_add(1, Relaxed);
    }
    if E8_FORCE.swap(false, Relaxed) && !p.paused_before && p.command != Some(true) && q.phase_before != Phase::Quiet {
        E8_COUNTS[1].fetch_add(1, Relaxed);
    }
    for l in &q.links {
        let i = match l {
            (Phase::Quiet, Phase::Crisis) => 2,
            (Phase::Crisis, Phase::Result) => 3,
            (Phase::Quiet, Phase::Result) => 4,
            _ => 5,
        };
        E8_COUNTS[i].fetch_add(1, Relaxed);
    }
}

fn e8_owners(p: Box<dyn std::any::Any + Send>) -> String {
    let msg = p
        .downcast_ref::<String>()
        .cloned()
        .or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()))
        .unwrap_or_default();
    let owners = msg.split("owned by ").nth(1).and_then(|s| s.split(':').next()).unwrap_or("?");
    if !msg.contains("owned by ") { return format!("CRASH {}", msg.chars().take(60).collect::<String>().replace(char::is_whitespace, "_")); }
    let what = if msg.contains("PauseTrans") {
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

fn e8_hash(bytes: impl Iterator<Item = u8>) -> String {
    let d = bytes.fold(0xcbf29ce484222325u64, |h, b| (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3));
    format!("{d:016x}")
}

fn e8_digest(r: &Runner) -> String {
    let log = serde_json::to_string(&r.log).unwrap();
    let state = serde_json::to_string(&r.sim.snapshot().state).unwrap();
    e8_hash(log.bytes().chain(state.bytes()).chain([u8::from(r.sim.is_paused())]))
}

fn e8_seq(seq: &[Act]) -> String {
    let seq = seq.to_vec();
    match std::panic::catch_unwind(move || e8_digest(&run_acts(&seq))) {
        Ok(d) => d,
        Err(p) => e8_owners(p),
    }
}

fn e8_route(seed: u64) -> String {
    match std::panic::catch_unwind(move || {
        let (log, _, _) = run_route_full(seed, true);
        e8_hash(log.bytes())
    }) {
        Ok(d) => d,
        Err(p) => e8_owners(p),
    }
}

fn e8_long() -> String {
    match std::panic::catch_unwind(|| {
        let mut r = Runner::standard();
        r.step(&[Command::Pivot { target: PivotTarget::Bridge }]);
        let mut watch = MeterWatch::start(&r);
        let mut last_phase = 0u8;
        for _ in 0..6000 {
            if r.sim.is_ended() {
                break;
            }
            r.step(&[Command::Uplink { kind: ActionKind::Camera }]);
            assert_invariants(&r, &mut last_phase);
            watch.check(&r, None);
        }
        format!("ended {} clock {:.3} {}", r.sim.is_ended(), r.sim.state().t, e8_digest(&r))
    }) {
        Ok(d) => d,
        Err(p) => e8_owners(p),
    }
}

#[test]
fn e8_probe() {
    std::panic::set_hook(Box::new(|_| {}));
    let c = |i: usize| E8_COUNTS[i].swap(0, Relaxed);
    let line = |what: &str| {
        println!(
            "E8C {what} resumes-of-paused {} force-crisis-on-running-nonquiet {} links q>c {} c>r {} q>r {} other {}",
            c(0), c(1), c(2), c(3), c(4), c(5)
        )
    };
    for seq in all_act_sequences() {
        let name = seq.iter().map(|a| format!("{a:?}")).collect::<Vec<_>>().join(",");
        println!("E8S {name} {}", e8_seq(&seq));
    }
    line("sequences");
    for seed in 0..64u64 {
        println!("E8R {seed} {}", e8_route(seed));
    }
    line("routes");
    println!("E8L {}", e8_long());
    line("long");
}
