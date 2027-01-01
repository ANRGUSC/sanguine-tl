use std::{
    hint::black_box,
    io::{self, Read},
    time::Instant,
};
type U = usize;
struct Graph<const W: usize> {
    s: Vec<U>,
    p: Vec<U>,
    incoming: Vec<U>,
    slot: Vec<U>,
    o: Vec<U>,
    t: Vec<U>,
    a: Vec<U>,
    e: Vec<[U; W]>,
    depth: U,
}
impl<const W: usize> Graph<W> {
    #[inline(always)]
    fn to(&self, j: U) -> U {
        if W == 0 {
            self.t[j]
        } else {
            self.e[j][0]
        }
    }
    fn push(&mut self, t: U, k: U, real: bool) {
        if W == 0 {
            self.t.push(t);
            self.a.push(k)
        } else {
            let mut x = [0; W];
            x[0] = t;
            x[1] = k;
            if W == 5 {
                x[1] = real as U;
                x[2] = k;
                x[3] = real as U;
                x[4] = k
            }
            self.e.push(x)
        }
    }
    fn len(&self) -> U {
        if W == 0 {
            self.t.len()
        } else {
            self.e.len()
        }
    }
}
#[inline(never)]
fn build<const W: usize>(o: &[U], t: &[U], st: bool, res: bool, rows: &[Vec<U>]) -> Graph<W> {
    let n = o.len() - 1;
    assert!(n > 0 && o[0] == 0 && o[n] == t.len());
    let mut g = Graph {
        s: vec![0],
        p: vec![0],
        incoming: vec![0],
        slot: vec![0],
        o: vec![0],
        t: vec![],
        a: vec![],
        e: vec![],
        depth: 0,
    };
    if res {
        for v in [&mut g.s, &mut g.p, &mut g.incoming, &mut g.slot, &mut g.o] {
            v.reserve_exact(n)
        }
        if W == 0 {
            g.t.reserve_exact(t.len());
            g.a.reserve_exact(t.len())
        } else {
            g.e.reserve_exact(t.len())
        }
    }
    let (mut level, mut end) = (0, 1);
    for i in 0..n {
        assert!(i < g.s.len() && o[i + 1] >= o[i] && o[i + 1] <= t.len());
        if i == end {
            level += 1;
            end = g.s.len()
        }
        for j in o[i]..o[i + 1] {
            let k = j - o[i];
            let v = if rows.is_empty() { t[j] } else { rows[i][k] };
            assert!(v < n && v <= g.s.len());
            if v == g.s.len() {
                g.s.push(v);
                g.p.push(i);
                g.incoming.push(j);
                g.slot.push(k);
                g.depth = level + 1
            }
            g.push(v, k, true)
        }
        if st && o[i] == o[i + 1] {
            g.push(i, U::MAX, false)
        }
        g.o.push(g.len())
    }
    g
}
#[inline(never)]
fn ag<const W: usize>(g: &Graph<W>, goal: &[bool]) -> (Vec<bool>, u128) {
    let n = g.s.len();
    let mut off = vec![0; n + 1];
    let mut deg = vec![0; n];
    let mut cur = vec![0; n];
    for i in 0..n {
        let d = g.o[i + 1] - g.o[i];
        let plus = (d == 0) as U;
        deg[i] = d + plus;
        off[i + 1] = plus
    }
    for j in 0..g.len() {
        off[g.to(j) + 1] += 1
    }
    for i in 0..n {
        cur[i] = off[i];
        off[i + 1] += off[i]
    }
    let mut src = vec![0; off[n]];
    for i in 0..n {
        for j in g.o[i]..g.o[i + 1] {
            let v = g.to(j);
            src[cur[v]] = i;
            cur[v] += 1
        }
        if g.o[i] == g.o[i + 1] {
            src[cur[i]] = i;
            cur[i] += 1
        }
    }
    let mark = Instant::now();
    let mut atom = vec![];
    for &v in goal {
        atom.push(v)
    }
    let mut hit = vec![false; n];
    let mut pending = vec![0; n];
    let mut q = vec![];
    for i in 0..n {
        pending[i] = deg[i];
        if !atom[i] {
            hit[i] = true;
            q.push(i)
        }
    }
    black_box(&pending);
    let mut h = 0;
    while h < q.len() {
        let v = q[h];
        h += 1;
        for j in off[v]..off[v + 1] {
            let p = src[j];
            if !hit[p] {
                hit[p] = true;
                q.push(p)
            }
        }
    }
    let mut row = vec![];
    for &v in &hit {
        row.push(!v)
    }
    let mut labels = vec![];
    for &v in &row {
        labels.push(v)
    }
    (labels, mark.elapsed().as_nanos())
}
fn run<const W: usize>(mode: &str) {
    let mut text = String::new();
    io::stdin().read_to_string(&mut text).unwrap();
    let mut it = text.split_whitespace().map(|x| x.parse::<U>().unwrap());
    let n = it.next().unwrap();
    let mut o = vec![0];
    let mut t = vec![];
    let mut goal = vec![];
    let mut rows = vec![];
    for _ in 0..n {
        goal.push(it.next().unwrap() == 1);
        let d = it.next().unwrap();
        for _ in 0..d {
            t.push(it.next().unwrap())
        }
        o.push(t.len())
    }
    if mode == "nested" {
        for i in 0..n {
            rows.push(t[o[i]..o[i + 1]].to_vec())
        }
    }
    let st = mode.ends_with("loop");
    let mut first = None;
    for rep in 0..4 {
        let a = Instant::now();
        let g = build::<W>(&o, &t, st, mode == "reserve", &rows);
        let b = a.elapsed().as_nanos();
        black_box(&g);
        assert_eq!(g.s.len(), n);
        for i in 0..n {
            assert_eq!(g.s[i], i);
            let d = o[i + 1] - o[i];
            assert_eq!(g.o[i + 1] - g.o[i], d + (st && d == 0) as U);
            for k in 0..d {
                let j = g.o[i] + k;
                assert_eq!(g.to(j), t[o[i] + k]);
                assert_eq!(
                    if W == 0 {
                        g.a[j]
                    } else if W == 2 {
                        g.e[j][1]
                    } else {
                        g.e[j][4]
                    },
                    k
                )
            }
            if st && d == 0 {
                assert_eq!(g.to(g.o[i]), i)
            }
        }
        let a = Instant::now();
        let (l, prop) = ag(&g, &goal);
        let c = a.elapsed().as_nanos();
        if rep == 0 {
            println!(
                "labels {}",
                l.iter()
                    .map(|&x| if x { '1' } else { '0' })
                    .collect::<String>()
            )
        } else {
            assert_eq!(first.as_ref(), Some(&l));
        }
        if rep == 0 {
            first = Some(l);
        }
        println!("{rep} {b} {c} {prop}")
    }
}
fn main() {
    let m = std::env::args().nth(1).unwrap();
    if m.starts_with("wide") {
        run::<5>(&m)
    } else if m.starts_with("pair") {
        run::<2>(&m)
    } else {
        run::<0>(&m)
    }
}
