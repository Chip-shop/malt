use malt_sygus::{Examples, LazyLearner};
#[test]
fn refine() {
    let mut l = LazyLearner::default();
    let mut x = Examples::parse("signals 2 a 8 b 8 trace + 2 0 4 4 0 trace - 1 5 0").unwrap();
    let a = l.learn(&x).unwrap();
    x.traces.push((false, vec![vec![3, 3]]));
    let b = l.learn(&x).unwrap();
    assert!(!a.separates(&x));
    assert!(b.separates(&x));
}
#[test]
fn main_suite() {
    let dir = std::env::var_os("MALT_TRACES")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| {
            std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../../../../../lazy-egraph-v2/traces")
        });
    if !dir.exists() {
        return;
    }
    let mut files: Vec<_> = std::fs::read_dir(&dir)
        .unwrap()
        .flatten()
        .map(|x| x.file_name().into_string().unwrap())
        .filter(|s| s.starts_with(['A', 'B', 'C', 'D']) && s.ends_with(".s1.traces"))
        .collect();
    files.sort();
    let read = |f: String| Examples::parse(&std::fs::read_to_string(dir.join(f)).unwrap()).unwrap();
    let (mut solved, mut exact) = (0, 0);
    for name in files {
        let held = read(name.replace(".s1.", ".heldout."));
        for seed in 1..=3 {
            let key = name.replace(".s1.", &format!(".s{seed}."));
            let train = read(key.clone());
            let t = std::time::Instant::now();
            let rule = LazyLearner::default().learn(&train);
            let ok = rule.as_ref().is_some_and(|r| r.separates(&train));
            let general = rule.as_ref().is_some_and(|r| r.separates(&held));
            println!("{key} {ok} {general} {:.6}", t.elapsed().as_secs_f64());
            solved += usize::from(ok);
            exact += usize::from(general);
        }
    }
    println!("solved {solved} held out {exact}");
    assert_eq!((solved, exact), (177, 177));
}

#[test]
fn interface_filter_invalidates_cached_output_bound() {
    let data =
        Examples::parse("signals 3 a 4 b 4 y 1 trace + 2 1 3 0 3 1 0 trace - 1 3 3 1").unwrap();
    let mut learner = LazyLearner::default();
    let _ = learner.learn(&data).unwrap();
    let rule = learner.learn_with_columns(&data, &[0, 1]).unwrap();
    let monitor = rule.monitor(malt_ir::formal::Monitor {
        signals: data
            .signals
            .into_iter()
            .map(|(s, w)| (s, w.into()))
            .collect(),
        ..Default::default()
    });
    let fact = monitor.facts[0].to_string();
    assert!(fact.contains("s0") && fact.contains("s1") && !fact.contains("s2"));
}

#[test]
fn payloads_and_transfer_guards() {
    use malt_sygus::transfer_guard;
    let rows = Examples::parse("signals 1 d 64 trace + 2 2 4 trace - 1 3").unwrap();
    assert!(LazyLearner::default().learn(&rows).is_none());
    let rows = Examples::parse("signals 2 q 64 d 64 trace + 2 0 4 4 2 trace - 2 0 4 3 2").unwrap();
    let rule = LazyLearner::default().learn(&rows).unwrap();
    assert!(rule.accepts(&[vec![0, u64::MAX], vec![u64::MAX, 3]]));
    let legal = [vec![true, false, false], vec![false, true, false]];
    let bad = [vec![true, true, false], vec![true, true, true]];
    assert_eq!(
        transfer_guard(&legal, &bad),
        Some(vec![(0, true), (1, true)])
    );
    assert_eq!(transfer_guard(&legal, &legal), None);
}

fn facts(rule: malt_sygus::Rule, signals: &[(String, u8)]) -> Vec<String> {
    let monitor = rule.monitor(malt_ir::formal::Monitor {
        signals: signals
            .iter()
            .map(|(s, w)| (s.clone(), (*w).into()))
            .collect(),
        ..Default::default()
    });
    monitor.facts.iter().map(ToString::to_string).collect()
}

#[test]
fn unsigned_values_of_unequal_widths_are_equal_only_where_no_wire_is() {
    let wide = "128'($unsigned(s0)) == 128'($unsigned(s1))";
    // A 22-bit field and its 32-bit copy. The other 32-bit word differs.
    let data =
        Examples::parse("signals 3 a 32 b 22 c 32 trace + 2 5 5 9 3fffff 3fffff 0 trace - 1 5 4 5")
            .unwrap();
    let rule = LazyLearner::default().learn(&data).unwrap();
    assert_eq!(facts(rule, &data.signals), [wide]);
    // A wire of the same width is preferred while it explains the runs.
    let mut data =
        Examples::parse("signals 3 a 32 b 22 c 32 trace + 2 5 5 5 7 7 7 trace - 1 5 4 4").unwrap();
    let mut learner = LazyLearner::default();
    let exact = "128'($unsigned(s0)) == 128'($unsigned(s2))";
    assert_eq!(facts(learner.learn(&data).unwrap(), &data.signals), [exact]);
    data.traces.push((false, vec![vec![5, 4, 5]]));
    assert_eq!(facts(learner.learn(&data).unwrap(), &data.signals), [wide]);
    // A column wider than a sample holds no value to compare.
    let mut token = Examples::parse("signals 2 a 32 n 64 trace + 2 0 0 1 1 trace - 1 5 4").unwrap();
    token.signals[1].1 = 65;
    assert!(LazyLearner::default().learn(&token).is_none());
    // One bit is a flag, never a value of another width.
    let flag = Examples::parse("signals 2 a 8 f 1 trace + 2 0 0 1 1 trace - 1 0 1").unwrap();
    let rule = LazyLearner::default().learn(&flag);
    assert!(rule.is_none_or(|r| facts(r, &flag.signals) != [wide]));
}

/// A command of the cycle before sets `valid` and selects the `size`.
/// Signals: valid, size, start, swap, sel, rows, cols.
fn command(seed: &mut u64, rows: Option<u64>) -> Vec<u64> {
    let mut draw = |n: u64| {
        *seed ^= *seed << 13;
        *seed ^= *seed >> 7;
        *seed ^= *seed << 17;
        *seed % n
    };
    let (start, swap, sel, cols) = (draw(2), draw(2), draw(4), draw(1 << 16));
    vec![0, 0, start, swap, sel, rows.unwrap_or(draw(1 << 16)), cols]
}
fn answered(mut rows: Vec<Vec<u64>>) -> Vec<Vec<u64>> {
    for t in 1..rows.len() {
        let p = rows[t - 1].clone();
        let hit = p[2] == 1 && p[4] == 1;
        rows[t][0] = u64::from(hit);
        rows[t][1] = if hit {
            p[if p[3] == 1 { 5 } else { 6 }]
        } else {
            0
        };
    }
    rows
}

#[test]
fn an_event_of_three_facts_is_answered_one_cycle_later() {
    use malt_ir::Op::Eq;
    use malt_sygus::{Rule, Word::*};
    let signals = [
        ("valid", 1),
        ("size", 16),
        ("start", 1),
        ("swap", 1),
        ("sel", 9),
    ]
    .into_iter()
    .chain([("rows", 16), ("cols", 16)])
    .map(|(s, w)| (s.to_string(), w))
    .collect();
    let mut seed = 11;
    let mut traces: Vec<(bool, Vec<Vec<u64>>)> = (0..4)
        .map(|_| {
            (
                true,
                answered((0..256).map(|_| command(&mut seed, None)).collect()),
            )
        })
        .collect();
    // One command carries a rare value. It witnesses a guard and corroborates none.
    let rare = 0x1234;
    traces[0].1[9] = vec![0, 0, 1, 0, 1, rare, 77];
    traces[0].1 = answered(std::mem::take(&mut traces[0].1));
    // The same command with no valid, and each selection with another size.
    for (swap, valid, size) in [(0, 0, 9), (0, 1, 8), (1, 1, 8)] {
        let cut = vec![valid, size, 0, 0, 0, 0, 0];
        traces.push((false, vec![vec![0, 0, 1, swap, 1, rare, 9], cut]));
    }
    let data = Examples { signals, traces };
    let started = std::time::Instant::now();
    let rule = LazyLearner::default()
        .learn_with_columns(&data, &[0, 1])
        .unwrap();
    assert!(started.elapsed().as_secs_f64() < 1.0);
    let Rule::Clauses(clauses) = &rule else {
        panic!()
    };
    let event = |swap: Option<bool>| {
        let mut guard = vec![(Past(2), true)];
        guard.extend(swap.map(|s| (Past(3), s)));
        guard.push((Bin(Eq, Past(4).into(), Constant(1).into()), true));
        guard
    };
    let size = |from| Bin(Eq, Var(1).into(), Past(from).into());
    let mut learned: Vec<_> = clauses
        .iter()
        .map(|c| (c.guard.clone(), c.test.clone()))
        .collect();
    learned.sort_by_key(|(guard, _)| guard.len());
    let valid = Bin(Eq, Var(0).into(), Constant(1).into());
    let expected = [
        (event(None), valid),
        (event(Some(false)), size(6)),
        (event(Some(true)), size(5)),
    ];
    assert_eq!(learned, expected);
    let targeted = LazyLearner::default()
        .learn_for_targets(&data, &[0, 1])
        .unwrap();
    assert_eq!(
        facts(targeted, &data.signals),
        facts(rule.clone(), &data.signals)
    );
    // Runs that the learner has not seen, with other payloads.
    let fresh = answered((0..64).map(|_| command(&mut seed, Some(3))).collect());
    assert!(rule.accepts(&fresh));
    let at = (0..63)
        .find(|&t| fresh[t][2] == 1 && fresh[t][4] == 1)
        .unwrap();
    for column in [0, 1] {
        let mut broken = fresh.clone();
        broken[at + 1][column] ^= 1;
        assert!(!rule.accepts(&broken));
    }
}

#[test]
fn a_single_flag_still_guards_a_transport() {
    // Nothing here needs an event: the first tier answers as before.
    let data = Examples::parse(
        "signals 3 v 1 d 16 s 16 trace + 4 0 0 7 1 5 8 0 8 9 1 2 3 trace - 2 1 0 6 0 5 1",
    )
    .unwrap();
    let rule = LazyLearner::default().learn(&data).unwrap();
    assert_eq!(
        facts(rule, &data.signals),
        ["!p0 || 128'($unsigned(s1)) == 128'($unsigned(p2))"]
    );
}

#[test]
fn target_in_a_past_guard_is_insufficient() {
    use malt_sygus::{Rule, Word::*};
    // Both target && !env |=> env and start |=> target fit the samples.
    let data = Examples::parse(
        "signals 3 target 1 env 1 start 1
         trace + 2 1 0 1  1 1 0
         trace + 2 1 0 0  0 1 1
         trace + 2 0 0 1  1 0 0
         trace + 2 1 1 1  1 0 1
         trace + 2 0 1 0  0 0 0
         trace - 2 1 0 1  0 0 0",
    )
    .unwrap();
    let mut learner = LazyLearner::default();
    let old = learner.learn_with_columns(&data, &[0]).unwrap();
    let next = learner.learn_for_targets(&data, &[0]).unwrap();
    let legal = [vec![1, 0, 1], vec![1, 0, 0]];
    assert!(!old.accepts(&legal));
    assert!(next.accepts(&legal));
    let Rule::Clauses(cs) = next else { panic!() };
    assert_eq!(cs.len(), 1);
    assert_eq!(
        cs[0].test,
        Bin(malt_ir::Op::Eq, Var(0).into(), Constant(1).into())
    );
}

#[test]
fn flag_implication_can_constrain_either_port() {
    use malt_sygus::{Rule, Word::*};
    let data =
        Examples::parse("signals 2 valid_in 1 valid_out 1 trace + 3 0 0 0 1 1 1 trace - 1 1 0")
            .unwrap();
    let mut learner = LazyLearner::default();
    for (target, guard, value) in [(0, (Var(1), false), 0), (1, (Var(0), true), 1)] {
        let Rule::Clauses(cs) = learner.learn_for_targets(&data, &[target]).unwrap() else {
            panic!()
        };
        assert_eq!(cs.len(), 1);
        assert_eq!(cs[0].guard, [guard]);
        assert_eq!(
            cs[0].test,
            Bin(malt_ir::Op::Eq, Var(target).into(), Constant(value).into())
        );
    }
}

#[test]
fn local_invariants_remain_available_outside_target_mode() {
    let data = Examples::parse("signals 2 port 1 local 1 trace + 2 0 0 1 0 trace - 1 1 1").unwrap();
    let mut learner = LazyLearner::default();
    let local = learner.learn(&data).unwrap();
    assert!(!local.accepts(&[vec![0, 1]]));
    assert!(
        !learner
            .learn_with_columns(&data, &[1])
            .unwrap()
            .accepts(&[vec![0, 1]])
    );
    assert!(learner.learn_for_targets(&data, &[]).is_none());
}

#[test]
fn machine_must_use_a_target() {
    // Every adjacent pair in the negative trace also occurs in a positive trace.
    let data = Examples::parse(
        "signals 2 flag 1 idle 1
         trace + 3 1 0 1 0 0 0
         trace + 3 0 0 1 0 1 0
         trace - 3 1 0 1 0 1 0",
    )
    .unwrap();
    let mut learner = LazyLearner::default();
    let rule = learner.learn_for_targets(&data, &[0]).unwrap();
    assert!(matches!(rule, malt_sygus::Rule::Automaton(..)));
    assert!(learner.learn_for_targets(&data, &[1]).is_none());
}
