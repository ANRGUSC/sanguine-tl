// The protocol implementations are imported from the pinned SRTL checkout.
#![allow(unused_imports, dead_code)]
mod twopc;
mod raft;

use stateright::{Model, temporal::{Ctl, Formula, Fairness, Graph, Mode, Verdict}};
use std::collections::HashMap;
use std::hash::Hash;
use std::io::{self, Read, Write};
use std::time::Instant;

struct Table {
    labels: Vec<bool>,
    rows: Vec<Vec<usize>>,
}

// Unroll only when a horizon is supplied. Each Raft vertex is then
// (concrete actor state, number of transitions since initialization).
fn export<M: Model>(model: M, horizon: Option<usize>, goal: impl Fn(&M::State) -> bool)
where M::State: Eq + Hash + Clone {
    let mut roots = model.init_states();
    assert_eq!(roots.len(), 1);
    let start = (roots.pop().unwrap(), 0usize);
    let mut ids = HashMap::from([(start.clone(), 0usize)]);
    let mut states = vec![start];
    let mut rows = Vec::new();
    let mut labels = Vec::new();
    while rows.len() < states.len() {
        let (state, depth) = states[rows.len()].clone();
        assert!(model.within_boundary(&state));
        labels.push(goal(&state));
        let mut actions = vec![];
        if Some(depth) != horizon {
            model.actions(&state, &mut actions);
        }
        let mut row = vec![];
        for a in actions {
            if let Some(t) = model.next_state(&state, a) {
                let next = (t, if horizon.is_some() { depth + 1 } else { 0 });
                let id = *ids.entry(next.clone()).or_insert_with(|| {
                    let id = states.len();
                    assert!(id < 300_000, "state budget exceeded");
                    states.push(next);
                    id
                });
                row.push(id);
            }
        }
        rows.push(row);
    }
    assert!(labels.iter().any(|x| *x) && labels.iter().any(|x| !*x));
    let mut out = io::BufWriter::new(io::stdout().lock());
    write!(out, "{}", rows.len()).unwrap();
    for (label, row) in labels.iter().zip(rows) {
        write!(out, " {} {}", *label as u8, row.len()).unwrap();
        for t in row { write!(out, " {t}").unwrap(); }
    }
}

impl Model for Table {
    type State = usize;
    type Action = usize;
    fn init_states(&self) -> Vec<usize> { vec![0] }
    fn actions(&self, s: &usize, out: &mut Vec<usize>) {
        out.extend(0..self.rows[*s].len());
    }
    fn next_state(&self, s: &usize, a: usize) -> Option<usize> {
        self.rows[*s].get(a).copied()
    }
}

fn check_rows(g: &Graph<'_, Table>, m: &Table) {
    let n = m.rows.len();
    assert_eq!(g.states().len(), n);
    assert_eq!(g.initial(), &[0]);
    for (s, row) in m.rows.iter().enumerate() {
        assert_eq!(g.states()[s], s);
        let edges = g.edges(s);
        assert_eq!(edges.len(), row.len().max(1));
        if row.is_empty() {
            assert_eq!(edges[0].to, s);
            assert_eq!(edges[0].action, None);
        }
        for (j, &t) in row.iter().enumerate() {
            assert_eq!((edges[j].action,edges[j].to),(Some(j),t));
        }
    }
}

// Rebuild once per trial, and time the two queries on the same stored graph.
fn safety(m: &Table) {
    let labels = m.labels.clone();
    let ctl = Ctl::state("safe", move |s: &usize| labels[*s]).ag();
    let labels = m.labels.clone();
    let ltl = Formula::state("safe", move |s: &usize| labels[*s]).always();
    let mut first = None;
    for rep in 0..4 {
        let start = Instant::now();
        let g = Graph::explore(m, Mode::Terminal, Default::default()).unwrap();
        let build_ns = start.elapsed().as_nanos();
        check_rows(&g, m);
        let start = Instant::now();
        let labels = g.ctl_labels(&ctl).unwrap();
        let ctl_ns = start.elapsed().as_nanos();
        let start = Instant::now();
        let result = g.check(&ltl, &[]);
        let ltl_ns = start.elapsed().as_nanos();
        match result {
            Verdict::Verified => assert!(labels[0]),
            Verdict::Violated(t) => {
                assert!(!labels[0] && g.replay(&t));
                assert_eq!(g.holds(&t, &ltl), Some(false));
            }
            x => panic!("inconclusive safety query {x:?}"),
        }
        assert_eq!(labels.len(), m.rows.len());
        if let Some(previous) = &first {
            assert_eq!(previous, &labels);
        } else {
            println!("labels {}", labels.iter().map(|x| if *x {'1'} else {'0'}).collect::<String>());
            first = Some(labels);
        }
        println!("{rep} {build_ns} {ctl_ns} {ltl_ns}");
    }
}

fn measure(large: bool) {
    let mut text = String::new();
    io::stdin().read_to_string(&mut text).unwrap();
    let mut ints = text.split_whitespace().map(|x| x.parse::<usize>().unwrap());
    let n = ints.next().unwrap();
    let mut m = Table { labels: Vec::new(), rows: Vec::new() };
    for _ in 0..n {
        m.labels.push(ints.next().unwrap() == 1);
        let k = ints.next().unwrap();
        m.rows.push(ints.by_ref().take(k).collect());
    }
    assert!(ints.next().is_none());
    if large { return safety(&m); }
    let g = Graph::explore(&m, Mode::Terminal, Default::default()).unwrap();
    check_rows(&g, &m);
    let labels = m.labels.clone();
    let ctl = Ctl::state("goal", move |s: &usize| labels[*s]).ef().ag();
    let labels = m.labels.clone();
    let ltl = Formula::state("goal", move |s: &usize| labels[*s]).eventually();
    let weak = [Fairness::weak("change", |s:&usize,_:&usize,t:&usize| s!=t)];
    for rep in 0..8 {
        let begin = Instant::now();
        let labels = g.ctl_labels(&ctl).unwrap();
        let elapsed = begin.elapsed().as_nanos();
        if rep == 0 {
            println!("labels {}", labels.iter().map(|x| if *x {'1'} else {'0'}).collect::<String>());
        }
        println!("ctl {rep} {elapsed} {}", labels[0] as u8);
        for (name, fairness) in [("plain",&weak[..0]), ("weak",&weak[..])] {
            let begin = Instant::now();
            let result = g.check(&ltl, fairness);
            let elapsed = begin.elapsed().as_nanos();
            let truth = match result {
                Verdict::Verified => 1,
                Verdict::Violated(t) => {
                    assert!(g.replay(&t) && g.fair(&t, fairness));
                    assert_eq!(g.holds(&t, &ltl), Some(false));
                    0
                }
                x => panic!("unexpected {x:?}"),
            };
            println!("{name} {rep} {elapsed} {truth}");
        }
    }
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    match args[1].as_str() {
        "2pc" => twopc::fixture(args[2].parse().unwrap()),
        "raft" => raft::fixture(args[2].parse().unwrap(), args[3].parse().unwrap()),
        "measure" => measure(false),
        "safety" => measure(true),
        _ => panic!("expected 2pc, raft, measure or safety"),
    }
}
