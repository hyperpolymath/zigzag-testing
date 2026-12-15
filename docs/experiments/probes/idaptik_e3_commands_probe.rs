// SPDX-License-Identifier: MPL-2.0
// Probe for docs/experiments/E3-command-rules.adoc. Not compiled here.
// Appended to a scratch copy of IDApTIK's crates/idaptik-core/tests/zigzag.rs
// (the harness of IDApTIK PR 357 on main 058d03b); never committed there. It
// also needs three one-line hooks in the harness: a call to e7_note in
// MeterWatch::observe_command, and E7_FORCE set where force-crisis is issued.
// ---- E3 seventh run: probe (scratch copy only; not part of IDApTIK) ----
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};
static E7_FORCE: AtomicBool = AtomicBool::new(false);
// resumes of a paused run; force-crisis on a running non-quiet run;
// links quiet->crisis, crisis->result, quiet->result, other
static E7_COUNTS: [AtomicUsize; 6] = [
    AtomicUsize::new(0), AtomicUsize::new(0), AtomicUsize::new(0),
    AtomicUsize::new(0), AtomicUsize::new(0), AtomicUsize::new(0),
];

fn e7_note(p: &PauseTrans, q: &PhaseTrans) {
    if p.command == Some(false) && p.paused_before {
        E7_COUNTS[0].fetch_add(1, Relaxed);
    }
    if E7_FORCE.swap(false, Relaxed) && !p.paused_before && p.command != Some(true) && q.phase_before != Phase::Quiet {
        E7_COUNTS[1].fetch_add(1, Relaxed);
    }
    for l in &q.links {
        let i = match l {
            (Phase::Quiet, Phase::Crisis) => 2,
            (Phase::Crisis, Phase::Result) => 3,
            (Phase::Quiet, Phase::Result) => 4,
            _ => 5,
        };
        E7_COUNTS[i].fetch_add(1, Relaxed);
    }
}

fn e7_owners(p: Box<dyn std::any::Any + Send>) -> String {
    let msg = p
        .downcast_ref::<String>()
        .cloned()
        .or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()))
        .unwrap_or_default();
    let owners = msg.split("owned by ").nth(1).and_then(|s| s.split(':').next()).unwrap_or("?");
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

fn e7_hash(bytes: impl Iterator<Item = u8>) -> String {
    let d = bytes.fold(0xcbf29ce484222325u64, |h, b| (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3));
    format!("{d:016x}")
}

fn e7_digest(r: &Runner) -> String {
    let log = serde_json::to_string(&r.log).unwrap();
    let state = serde_json::to_string(&r.sim.snapshot().state).unwrap();
    e7_hash(log.bytes().chain(state.bytes()).chain([u8::from(r.sim.is_paused())]))
}

fn e7_seq(seq: &[Act]) -> String {
    let seq = seq.to_vec();
    match std::panic::catch_unwind(move || e7_digest(&run_acts(&seq))) {
        Ok(d) => d,
        Err(p) => e7_owners(p),
    }
}

fn e7_route(seed: u64) -> String {
    match std::panic::catch_unwind(move || {
        let (log, _, _) = run_route_full(seed, true);
        e7_hash(log.bytes())
    }) {
        Ok(d) => d,
        Err(p) => e7_owners(p),
    }
}

fn e7_long() -> String {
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
        format!("ended {} clock {:.3} {}", r.sim.is_ended(), r.sim.state().t, e7_digest(&r))
    }) {
        Ok(d) => d,
        Err(p) => e7_owners(p),
    }
}

#[test]
fn e7_probe() {
    std::panic::set_hook(Box::new(|_| {}));
    let c = |i: usize| E7_COUNTS[i].swap(0, Relaxed);
    let line = |what: &str| {
        println!(
            "E7C {what} resumes-of-paused {} force-crisis-on-running-nonquiet {} links q>c {} c>r {} q>r {} other {}",
            c(0), c(1), c(2), c(3), c(4), c(5)
        )
    };
    for seq in all_act_sequences() {
        let name = seq.iter().map(|a| format!("{a:?}")).collect::<Vec<_>>().join(",");
        println!("E7S {name} {}", e7_seq(&seq));
    }
    line("sequences");
    for seed in 0..64u64 {
        println!("E7R {seed} {}", e7_route(seed));
    }
    line("routes");
    println!("E7L {}", e7_long());
    line("long");
}
