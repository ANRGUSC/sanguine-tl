//! Within-Rust control for the cost of constructing and traversing a reverse
//! index. This isolates a layout plus its construction algorithm, not an
//! entire checker or language. Input is the common scale.py adjacency table.
//! Parsing, comparison, destruction of the finished index and output are
//! untimed. Index construction includes any temporary allocation and cleanup.
use std::hint::black_box;
use std::io::{self, Read};
use std::time::Instant;

struct Table {
    safe: Vec<bool>,
    rows: Vec<Vec<usize>>,
}

impl Table {
    fn parse(text: &str) -> Self {
        let mut words = text.split_whitespace().map(|x| x.parse::<usize>().unwrap());
        let n = words.next().unwrap();
        assert!(n > 0);
        let mut safe = Vec::with_capacity(n);
        let mut rows = Vec::with_capacity(n);
        for _ in 0..n {
            let bit = words.next().unwrap();
            assert!(bit <= 1);
            safe.push(bit == 1);
            let width = words.next().unwrap();
            let row: Vec<_> = words.by_ref().take(width).collect();
            assert!(row.len() == width && row.iter().all(|&i| i < n));
            rows.push(row);
        }
        assert!(words.next().is_none());
        Self { safe, rows }
    }

    fn edges(&self, mut visit: impl FnMut(usize, usize)) {
        for (src, row) in self.rows.iter().enumerate() {
            if row.is_empty() {
                visit(src, src); // Terminal completion
            }
            for &dst in row {
                visit(src, dst);
            }
        }
    }
}

trait Reverse {
    fn build(table: &Table) -> Self;
    fn predecessors(&self, i: usize) -> &[usize];
}

impl Reverse for Vec<Vec<usize>> {
    fn build(table: &Table) -> Self {
        let mut rows = vec![Vec::new(); table.rows.len()];
        table.edges(|src, dst| rows[dst].push(src));
        rows
    }

    fn predecessors(&self, i: usize) -> &[usize] {
        &self[i]
    }
}

struct Csr {
    offsets: Vec<usize>,
    sources: Vec<usize>,
}

impl Reverse for Csr {
    fn build(table: &Table) -> Self {
        let n = table.rows.len();
        let mut offsets = vec![0; n + 1];
        table.edges(|_, dst| offsets[dst + 1] += 1);
        for i in 0..n {
            offsets[i + 1] += offsets[i];
        }
        let mut cursor = offsets[..n].to_vec();
        let mut sources = vec![0; offsets[n]];
        table.edges(|src, dst| {
            sources[cursor[dst]] = src;
            cursor[dst] += 1;
        });
        Self { offsets, sources }
    }

    fn predecessors(&self, i: usize) -> &[usize] {
        &self.sources[self.offsets[i]..self.offsets[i + 1]]
    }
}

// AG safe is the complement of states that can reach any unsafe vertex.
fn ag(index: &impl Reverse, safe: &[bool]) -> Vec<bool> {
    let mut labels = safe.to_vec();
    let mut todo = Vec::new();
    for (i, &ok) in safe.iter().enumerate() {
        if !ok {
            todo.push(i);
        }
    }
    let mut head = 0;
    while head < todo.len() {
        for &src in index.predecessors(todo[head]) {
            if labels[src] {
                labels[src] = false;
                todo.push(src);
            }
        }
        head += 1;
    }
    labels
}

fn trial<R: Reverse>(table: &Table, expected: &mut Option<Vec<bool>>) -> [u128; 2] {
    let start = Instant::now();
    let index = black_box(R::build(black_box(table)));
    let build = start.elapsed().as_nanos();
    let start = Instant::now();
    let labels = black_box(ag(black_box(&index), black_box(&table.safe)));
    let propagate = start.elapsed().as_nanos();
    if let Some(bits) = expected.as_ref() {
        assert_eq!(bits, &labels);
    } else {
        *expected = Some(labels);
    }
    [build, propagate]
}

fn main() {
    let mut text = String::new();
    io::stdin().read_to_string(&mut text).unwrap();
    let table = Table::parse(&text);
    drop(text);
    let mut expected = None;
    let mut nested = [[0; 2]; 8];
    let mut csr = [[0; 2]; 8];
    // First two pairs are warmups. Retain all samples for independent analysis.
    for rep in 0..8 {
        for slot in 0..2 {
            if (rep + slot) % 2 == 0 {
                nested[rep] = trial::<Vec<Vec<usize>>>(&table, &mut expected);
            } else {
                csr[rep] = trial::<Csr>(&table, &mut expected);
            }
        }
    }
    let bits = expected.unwrap();
    let count = bits.iter().filter(|&&b| b).count();
    let labels: String = bits.iter().map(|&b| if b { '1' } else { '0' }).collect();
    println!(r#"{{"states":{},"ag_true":{},"labels":"{}","nested":{:?},"csr":{:?}}}"#,
             bits.len(), count, labels, nested, csr);
}

#[test]
fn completion_and_parallel_edges() {
    let t = Table::parse("2 1 2 1 1 0 0");
    let a = Vec::<Vec<usize>>::build(&t);
    let b = Csr::build(&t);
    assert_eq!(a.predecessors(1), &[0, 0, 1]);
    assert_eq!(b.predecessors(1), &[0, 0, 1]);
    assert_eq!(ag(&b, &t.safe), vec![false, false]);
}

#[test]
fn all_three_state_relations_against_forward_fixpoint() {
    for mask in 0usize..512 {
        let mut t = Table {
            safe: vec![],
            rows: (0..3).map(|i| (0..3).filter(|&j| mask & (1usize << (3*i + j)) != 0)
                .collect()).collect(),
        };
        let a = Vec::<Vec<usize>>::build(&t);
        let b = Csr::build(&t);
        for i in 0..3 {
            assert_eq!(a.predecessors(i), b.predecessors(i));
        }
        for assignment in 0usize..8 {
            t.safe = (0..3).map(|i| assignment & (1usize << i) != 0).collect();
            let mut expected = t.safe.clone();
            loop {
                let next: Vec<_> = (0..3).map(|i| {
                    t.safe[i] && t.rows[i].iter().all(|&j| expected[j])
                }).collect();
                if next == expected {
                    break;
                }
                expected = next;
            }
            assert_eq!(ag(&a, &t.safe), expected);
            assert_eq!(ag(&b, &t.safe), expected);
        }
    }
}
