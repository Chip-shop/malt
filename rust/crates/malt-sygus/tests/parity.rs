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
        signals: data.signals,
        ..Default::default()
    });
    let fact = monitor.facts[0].to_string();
    assert!(fact.contains("s0") && fact.contains("s1") && !fact.contains("s2"));
}
