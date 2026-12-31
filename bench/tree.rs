// Standalone optimized Rust control. Retain the graph, depths and
// predecessors to measure comparable work on a complete tree.
use std::collections::HashMap;

fn step(s: u64, a: u64, n: u64) -> Option<u64> {
    let t = 2 * s + a;
    ((1..=2).contains(&a) && t < n).then_some(t)
}

fn main() {
    let n: u64 = std::env::args().nth(1).unwrap().parse().unwrap();
    assert!((1..=1_000_000).contains(&n));
    let mut states = vec![0u64];
    let mut ids = HashMap::from([(0u64, 0usize)]);
    let mut parents = vec![(0usize, 0u64)];
    let mut depths = vec![0u64];
    let mut offsets = vec![0usize];
    let mut targets = Vec::new();
    let mut actions = Vec::new();
    let mut i = 0;
    while i < states.len() {
        let s = states[i];
        for a in 1..=2 {
            if let Some(t) = step(s, a, n) {
                let child = *ids.entry(t).or_insert_with(|| {
                    let id = states.len();
                    states.push(t);
                    depths.push(depths[i] + 1);
                    parents.push((i, a));
                    id
                });
                targets.push(child);
                actions.push(a);
            }
        }
        i += 1;
        offsets.push(targets.len());
    }
    assert_eq!(states.len(), n as usize);
    assert_eq!(*depths.last().unwrap(), u64::from(n.ilog2()));
    let mut next = 1;
    for (i, &s) in states.iter().enumerate() {
        assert_eq!(s, i as u64);
        assert_eq!(offsets[i], next - 1);
        for a in 1..=2 {
            if 2 * i + a < n as usize {
                assert_eq!(targets[next - 1], next);
                assert_eq!(actions[next - 1], a as u64);
                next += 1;
            }
        }
    }
    assert_eq!(next, states.len());
    assert_eq!(offsets[states.len()], next - 1);
    assert!(states.iter().all(|s| *s < n));
    let mut id = states.iter().position(|s| *s == n - 1).unwrap();
    assert!(!states.contains(&n));
    while id != 0 {
        let (from, a) = parents[id];
        assert_eq!(step(states[from], a, n), Some(states[id]));
        id = from;
    }
    assert_eq!(states[id], 0);
    println!("ok rust {n}");
}
