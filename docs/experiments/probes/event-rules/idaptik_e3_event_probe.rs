// SPDX-License-Identifier: MPL-2.0
// Probe for docs/experiments/E3-event-rules.adoc. Not compiled here.
//
// The probe that was run is two parts appended to a scratch copy of the
// harness with the event rules (IDApTIK draft PR 425):
//
// 1. ../idaptik_e3_inventory_probe.rs (the ninth run's trace probe, with its
//    three fixes) from its first line down to, and not including, `fn e9_run`,
//    with one change: in `e9_owners`, two branches are added ahead of the
//    others, so that a failure whose message contains "EventTrans" is classed
//    "event" and one containing "BodyTrans" is classed "body".
// 2. This file.
//
// Hooks in the harness: `e9_step(r);` as the first line of assert_invariants;
// `e9_mark_snap();` after each restore of the live run; and, in check_tick
// after observe_events, `e11_note(&events, alarm_events);` where alarm_events
// is the number of AlarmChanged events in the tick.
// E9_RECORD=<file> records the unchanged trace; E9_BASE=<file> compares.
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
// Reach of the event rules: run openings held to E1; ticks ending paused;
// pause events; refused-input notices; uplink ticks; uplinks accepted;
// denials; pivot events; ledger changes; endings; ticks starting ended;
// alarm events; crises by timer, by usb, forced.
const E11_NAMES: [&str; 15] = [
    "openings", "paused-ticks", "pause-events", "notices", "uplink-ticks", "accepted",
    "denials", "pivot-events", "ledger-changes", "endings", "ended-before", "alarm-events",
    "crisis-timer", "crisis-usb", "crisis-forced",
];
static E11_COUNTS: [AtomicUsize; 15] = [const { AtomicUsize::new(0) }; 15];

fn e11_note(t: &EventTrans, alarm_events: usize) {
    let add = |i: usize, n: usize| {
        E11_COUNTS[i].fetch_add(n, Relaxed);
    };
    add(0, usize::from(t.opens_run));
    add(1, usize::from(t.paused_after));
    add(2, t.pause_events.len());
    add(3, t.noticed.len());
    add(4, usize::from(t.uplink_tick));
    add(5, t.acted);
    add(6, t.denials.len());
    add(7, usize::from(t.last_hops.is_some()));
    add(8, usize::from(!t.ledger_same));
    add(9, usize::from(!t.ended_before && t.ended_after));
    add(10, usize::from(t.ended_before));
    add(11, alarm_events);
    for r in &t.began_reasons {
        add(
            match r {
                CrisisReason::Timer => 12,
                CrisisReason::Usb => 13,
                CrisisReason::Test => 14,
            },
            1,
        );
    }
}

fn e11_hash(bytes: impl Iterator<Item = u8>) -> String {
    let d = bytes.fold(0xcbf29ce484222325u64, |h, b| (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3));
    format!("{d:016x}")
}

fn e11_digest(r: &Runner) -> String {
    let log = serde_json::to_string(&r.log).unwrap();
    let snap = r.sim.snapshot();
    let state = serde_json::to_string(&snap.state).unwrap();
    e11_hash(log.bytes().chain(state.bytes()).chain([u8::from(r.sim.is_paused())]).chain(snap.tick.to_le_bytes()))
}

fn e9_run(name: &str, f: impl FnOnce() -> String + std::panic::UnwindSafe) {
    let (outcome, digest) = match std::panic::catch_unwind(f) {
        Ok(d) => ("ok".to_owned(), d),
        Err(p) => (e9_owners(p), "-".to_owned()),
    };
    println!("E9O {name} {outcome} {digest}");
    e9_end(name, &outcome);
}

#[test]
fn e11_probe() {
    std::panic::set_hook(Box::new(|_| {}));
    e9_init();
    let line = |what: &str| {
        let counts: Vec<String> = E11_NAMES
            .iter()
            .enumerate()
            .map(|(i, n)| format!("{n} {}", E11_COUNTS[i].swap(0, Relaxed)))
            .collect();
        println!("E11C {what} {}", counts.join(" "));
    };
    for seq in all_act_sequences() {
        let name = seq.iter().map(|a| format!("{a:?}")).collect::<Vec<_>>().join(",");
        e9_run(&format!("S:{name}"), move || e11_digest(&run_acts(&seq)));
    }
    line("sequences");
    for seed in 0..64u64 {
        e9_run(&format!("R:{seed}"), move || {
            let (log, _, _) = run_route_full(seed, true);
            e11_hash(log.bytes())
        });
    }
    line("routes");
    e9_run("L:long", || {
        let mut r = Runner::standard();
        let camera = [Command::Uplink { kind: ActionKind::Camera }];
        r.step(&[Command::Pivot { target: PivotTarget::Bridge }]);
        let mut watch = MeterWatch::start(&r);
        let mut last_phase = 0u8;
        for _ in 0..6000 {
            if r.sim.is_ended() {
                break;
            }
            r.step(&camera);
            assert_invariants(&r, &mut last_phase);
            watch.check_tick(&r, &camera);
        }
        e11_digest(&r)
    });
    line("long");
    e9_run("L:walk", || {
        let mut r = Runner::standard();
        r.step(&[Command::Pivot { target: PivotTarget::Bridge }]);
        let mut watch = MeterWatch::start(&r);
        let mut last_phase = 0u8;
        for tick in 0..6000u32 {
            if r.sim.is_ended() {
                break;
            }
            let mut cmds = vec![Command::SetButton { button: Button::Right, down: true }];
            if tick % 40 == 0 {
                cmds.push(Command::Jump);
            }
            if tick % 55 == 0 {
                cmds.push(Command::Interact);
            }
            r.step(&cmds);
            assert_invariants(&r, &mut last_phase);
            watch.check_tick(&r, &cmds);
        }
        e11_digest(&r)
    });
    line("walk");
    if let Ok(path) = std::env::var("E9_RECORD") {
        E9S.with(|s| {
            let guard = s.borrow();
            let e = guard.as_ref().unwrap();
            let mut out: Vec<u8> = Vec::new();
            out.extend((e.cols.len() as u64).to_le_bytes());
            for run in &e.recorded {
                out.extend((run.len() as u64).to_le_bytes());
                for row in run {
                    for w in row {
                        out.extend(w.to_le_bytes());
                    }
                }
            }
            std::fs::write(path, out).unwrap();
        });
    }
}
