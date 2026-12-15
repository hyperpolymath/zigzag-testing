// SPDX-License-Identifier: CC-BY-SA-4.0
// Probe for docs/experiments/E3-meter-transitions.adoc. Appended to a scratch
// copy of IDApTIK's crates/idaptik-core/tests/zigzag.rs at 343f3fe; never
// committed there. It also needs one line in MeterWatch::observe that
// counts tick classes into E5_COUNTS. e5_probe_c was added after the
// first two gate controls failed to reach the gate.
// ---- E3 fifth run: probe (scratch copy only; not part of IDApTIK) ----
fn e5_owners(p: Box<dyn std::any::Any + Send>) -> String {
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
    format!("INVARIANT{}", owners.replace(' ', ""))
}

fn e5_digest(r: &Runner) -> String {
    let log = serde_json::to_string(&r.log).unwrap();
    let state = serde_json::to_string(&r.sim.snapshot().state).unwrap();
    let d = log
        .bytes()
        .chain(state.bytes())
        .chain([u8::from(r.sim.is_paused())])
        .fold(0xcbf29ce484222325u64, |h, b| {
            (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3)
        });
    format!("{d:016x}")
}

fn e5_seq(seq: &[Act]) -> String {
    let seq = seq.to_vec();
    match std::panic::catch_unwind(move || e5_digest(&run_acts(&seq))) {
        Ok(d) => d,
        Err(p) => e5_owners(p),
    }
}

fn e5_route(seed: u64) -> String {
    match std::panic::catch_unwind(move || {
        let (log, _, _) = run_route_full(seed, true);
        let d = log.bytes().fold(0xcbf29ce484222325u64, |h, b| {
            (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3)
        });
        format!("{d:016x}")
    }) {
        Ok(d) => d,
        Err(p) => e5_owners(p),
    }
}

/// M4 control, written before any run: spend bandwidth with the three
/// other uplinks until it is below the camera cost, then ask for a camera
/// uplink, checking the meter invariants on every tick.
fn e5_gate_script() -> String {
    match std::panic::catch_unwind(|| {
        let mut r = Runner::standard();
        let mut watch = MeterWatch::start(&r);
        let camera_cost = r.sim.definition().actions[&ActionKind::Camera].cost;
        let mut reached_at = None;
        for tick in 0..3000u32 {
            if r.sim.is_ended() {
                break;
            }
            if r.sim.state().bandwidth < camera_cost {
                reached_at = Some((tick, r.sim.state().bandwidth));
                break;
            }
            r.step(&[
                Command::Uplink { kind: ActionKind::Door },
                Command::Uplink { kind: ActionKind::Vacuum },
                Command::Uplink { kind: ActionKind::Lights },
            ]);
            watch.check(&r);
        }
        let Some((tick, bw)) = reached_at else {
            return format!("NOT-REACHED bandwidth {}", r.sim.state().bandwidth);
        };
        let before = r.log.len();
        r.step(&[Command::Uplink { kind: ActionKind::Camera }]);
        let accepted = r.log[before..]
            .iter()
            .any(|e| matches!(e, Event::UplinkAction { kind: ActionKind::Camera }));
        watch.check(&r);
        format!("REACHED tick {tick} bandwidth {bw:.3} camera-accepted {accepted} no-invariant-failure")
    }) {
        Ok(s) => s,
        Err(p) => format!("REACHED-OR-EARLIER {}", e5_owners(p)),
    }
}

#[test]
fn e5_probe() {
    std::panic::set_hook(Box::new(|_| {}));
    for seq in all_act_sequences() {
        let name = seq.iter().map(|a| format!("{a:?}")).collect::<Vec<_>>().join(",");
        println!("E5S {name} {}", e5_seq(&seq));
    }
    let c = |i: usize| E5_COUNTS[i].swap(0, std::sync::atomic::Ordering::Relaxed);
    println!("E5C sequences frozen {} quiet {} uplink {} other {}", c(0), c(1), c(2), c(3));
    for seed in 0..64u64 {
        println!("E5R {seed} {}", e5_route(seed));
    }
    println!("E5C routes frozen {} quiet {} uplink {} other {}", c(0), c(1), c(2), c(3));
    println!("E5G {}", e5_gate_script());
}
static E5_COUNTS: [std::sync::atomic::AtomicUsize; 4] = [
    std::sync::atomic::AtomicUsize::new(0),
    std::sync::atomic::AtomicUsize::new(0),
    std::sync::atomic::AtomicUsize::new(0),
    std::sync::atomic::AtomicUsize::new(0),
];

/// M4b, added after the first control could not spend bandwidth: put the
/// run below the camera cost through the snapshot seam, then ask for a
/// camera uplink.
fn e5_gate_seam() -> String {
    match std::panic::catch_unwind(|| {
        let mut r = Runner::standard();
        r.step(&[]);
        let mut snap = r.sim.snapshot();
        snap.state.bandwidth = 5.0;
        let def = snap.definition.clone();
        r.sim = GhostLobbySim::restore(def, snap).expect("restores");
        let mut watch = MeterWatch::start(&r);
        let before = r.log.len();
        r.step(&[Command::Uplink { kind: ActionKind::Camera }]);
        let accepted = r.log[before..]
            .iter()
            .any(|e| matches!(e, Event::UplinkAction { kind: ActionKind::Camera }));
        watch.check(&r);
        format!("camera-accepted {accepted} no-invariant-failure")
    }) {
        Ok(s) => s,
        Err(p) => e5_owners(p),
    }
}

#[test]
fn e5_probe_b() {
    std::panic::set_hook(Box::new(|_| {}));
    println!("E5H {}", e5_gate_seam());
}
#[test]
fn e5_probe_c() {
    std::panic::set_hook(Box::new(|_| {}));
    let out = match std::panic::catch_unwind(|| {
        let mut r = Runner::standard();
        r.step(&[Command::Pivot { target: PivotTarget::Bridge }]);
        let mut snap = r.sim.snapshot();
        snap.state.bandwidth = 5.0;
        let def = snap.definition.clone();
        r.sim = GhostLobbySim::restore(def, snap).expect("restores");
        let mut watch = MeterWatch::start(&r);
        let before = r.log.len();
        r.step(&[Command::Uplink { kind: ActionKind::Camera }]);
        let accepted = r.log[before..]
            .iter()
            .any(|e| matches!(e, Event::UplinkAction { kind: ActionKind::Camera }));
        let denied = r.log[before..].iter().any(|e| matches!(e, Event::UplinkDenied { .. }));
        watch.check(&r);
        format!("camera-accepted {accepted} denied {denied} no-invariant-failure")
    }) {
        Ok(s) => s,
        Err(p) => e5_owners(p),
    };
    println!("E5I {out}");
}
