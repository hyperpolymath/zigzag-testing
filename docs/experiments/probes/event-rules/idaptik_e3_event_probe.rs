// SPDX-License-Identifier: MPL-2.0
// Probe for docs/experiments/E3-event-rules.adoc. Not compiled here. Appended
// to a scratch copy of the harness with the event rules (IDApTIK branch
// claude/zigzag-event-rules-*), with four hooks: e9_step(r) as the first line
// of assert_invariants; e9_mark_snap() after each restore of the live run;
// and e11_note(&events, alarm_events) after observe_events in check_tick.
// E9_RECORD=<file> records the unchanged trace; E9_BASE=<file> compares.
// ---- E3 eleventh run: probe (scratch copy only; not part of IDApTIK) ----
// Records, per run and per step, a hash of every snapshot field and of the
// events of every kind emitted in the step; in compare mode reports which
// columns differ from the recorded unchanged run, at the first differing
// step (d0) and at any step (d).
use std::cell::RefCell;

struct E9 {
    cols: Vec<(String, String)>,
    base: Option<Vec<Vec<Vec<u64>>>>,
    recorded: Vec<Vec<Vec<u64>>>,
    run: Vec<Vec<u64>>,
    run_index: usize,
    log_len: usize,
    snap_step: bool,
    slow: Vec<u64>,
    first_done: bool,
    first_at_snap: bool,
    len_differs: bool,
    d0: BTreeSet<usize>,
    d: BTreeSet<usize>,
}

thread_local! {
    static E9S: RefCell<Option<E9>> = const { RefCell::new(None) };
}

fn e9_fnv(s: &str) -> u64 {
    s.bytes().fold(0xcbf29ce484222325u64, |h, b| {
        (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3)
    }) | 1
}

fn e9_init() {
    let cols: Vec<(String, String)> = OWNERSHIP
        .lines()
        .filter(|l| !l.starts_with('#') && !l.is_empty())
        .map(|l| {
            let c: Vec<&str> = l.split('\t').collect();
            (c[0].to_owned(), c[1].to_owned())
        })
        .collect();
    let base = std::env::var("E9_BASE").ok().map(|p| {
        let bytes = std::fs::read(p).expect("base trace");
        let mut words = bytes.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap()));
        let ncols = words.next().unwrap() as usize;
        assert_eq!(ncols, cols.len());
        let mut runs = Vec::new();
        while let Some(nrows) = words.next() {
            let mut rows = Vec::new();
            for _ in 0..nrows {
                rows.push((0..ncols).map(|_| words.next().unwrap()).collect());
            }
            runs.push(rows);
        }
        runs
    });
    E9S.with(|s| {
        *s.borrow_mut() = Some(E9 {
            cols,
            base,
            recorded: Vec::new(),
            run: Vec::new(),
            run_index: 0,
            log_len: 0,
            snap_step: false,
            slow: Vec::new(),
            first_done: false,
            first_at_snap: false,
            len_differs: false,
            d0: BTreeSet::new(),
            d: BTreeSet::new(),
        })
    });
}

fn e9_mark_snap() {
    E9S.with(|s| {
        if let Some(e) = s.borrow_mut().as_mut() {
            e.snap_step = true;
        }
    });
}

fn e9_step(r: &Runner) {
    E9S.with(|s| {
        let mut guard = s.borrow_mut();
        let Some(e) = guard.as_mut() else { return };
        let snap = r.sim.snapshot();
        let state = serde_json::to_value(&snap.state).unwrap();
        let first = e.run.is_empty();
        let refresh_slow = first || e.snap_step;
        if refresh_slow {
            e.slow = vec![
                e9_fnv(&serde_json::to_string(&snap.cfg).unwrap()),
                e9_fnv(&serde_json::to_string(&snap.definition).unwrap()),
                e9_fnv(&snap.format),
                e9_fnv(&serde_json::to_string(&snap.validation).unwrap()),
            ];
        }
        if r.log.len() < e.log_len {
            e.log_len = 0;
        }
        let events = &r.log[e.log_len..];
        let row: Vec<u64> = e
            .cols
            .iter()
            .map(|(kind, name)| match kind.as_str() {
                "snapshot" => match name.as_str() {
                    "cfg" => e.slow[0],
                    "definition" => e.slow[1],
                    "format" => e.slow[2],
                    "validation" => e.slow[3],
                    "paused" => u64::from(snap.paused) + 2,
                    "rng" => e9_fnv(&serde_json::to_string(&snap.rng).unwrap()),
                    "seed" => u64::from(snap.seed) + 1,
                    "tick" => snap.tick | (1 << 63),
                    other => panic!("unknown snapshot column {other}"),
                },
                "state" => state.get(name).map(|v| e9_fnv(&v.to_string())).unwrap_or(0),
                _ => {
                    let mut all = String::new();
                    for ev in events {
                        let dbg = format!("{ev:?}");
                        let k: String = dbg.chars().take_while(|c| c.is_ascii_alphanumeric()).collect();
                        if &k == name {
                            all.push_str(&dbg);
                            all.push('|');
                        }
                    }
                    if all.is_empty() { 0 } else { e9_fnv(&all) }
                }
            })
            .collect();
        e.log_len = r.log.len();
        if let Some(base) = &e.base {
            let step = e.run.len();
            match base.get(e.run_index).and_then(|rows| rows.get(step)) {
                Some(b) => {
                    let diff: Vec<usize> = (0..row.len()).filter(|i| row[*i] != b[*i]).collect();
                    if !diff.is_empty() {
                        if !e.first_done {
                            e.first_done = true;
                            e.first_at_snap = e.snap_step;
                            e.d0.extend(diff.iter().copied());
                        }
                        e.d.extend(diff);
                    }
                }
                None => e.len_differs = true,
            }
        }
        e.snap_step = false;
        e.run.push(row);
    });
}

fn e9_end(name: &str, outcome: &str) {
    E9S.with(|s| {
        let mut guard = s.borrow_mut();
        let Some(e) = guard.as_mut() else { return };
        if let Some(base) = &e.base {
            if base.get(e.run_index).map(|rows| rows.len()) != Some(e.run.len()) {
                e.len_differs = true;
            }
            if e.first_done || e.len_differs {
                let list = |set: &BTreeSet<usize>| {
                    set.iter().map(|i| i.to_string()).collect::<Vec<_>>().join(",")
                };
                println!(
                    "E9D {name} snap={} len={} d0={} d={} {outcome}",
                    u8::from(e.first_at_snap),
                    u8::from(e.len_differs),
                    list(&e.d0),
                    list(&e.d)
                );
            }
        }
        let run = std::mem::take(&mut e.run);
        e.recorded.push(run);
        e.run_index += 1;
        e.log_len = 0;
        e.snap_step = false;
        e.first_done = false;
        e.first_at_snap = false;
        e.len_differs = false;
        e.d0.clear();
        e.d.clear();
    });
}

fn e9_owners(p: Box<dyn std::any::Any + Send>) -> String {
    let msg = p
        .downcast_ref::<String>()
        .cloned()
        .or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()))
        .unwrap_or_default();
    if !msg.contains("owned by ") {
        return format!("CRASH_{}", msg.chars().take(50).collect::<String>().replace(char::is_whitespace, "_"));
    }
    let owners = msg.split("owned by ").nth(1).and_then(|s| s.split(':').next()).unwrap_or("?");
    let what = if msg.contains("EventTrans") {
        "event"
    } else if msg.contains("BodyTrans") {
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
