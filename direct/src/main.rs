use stateright::{Model, temporal::{Graph, Mode, Verdict}};
struct Network { n:u64, ring:bool }
impl Model for Network {
    type State=u64;
    type Action=u64;
    fn init_states(&self)->Vec<u64>{vec![0]}
    fn actions(&self,s:&u64,out:&mut Vec<u64>){
        if self.ring || 2*s+1 < self.n {out.push(1)} else {out.push(0)}
        if self.ring || 2*s+2 < self.n {out.push(2)}
    }
    fn next_state(&self,s:&u64,a:u64)->Option<u64>{
        Some(if self.ring {(s+a)%self.n} else if a==0 {*s} else {2*s+a})
    }
}
fn main(){
    let n:u64=std::env::args().nth(1).unwrap().parse().unwrap();
    let mode=std::env::args().nth(2).unwrap();
    let ring=mode=="ring";
    let m=Network{n,ring};
    let g=Graph::explore(&m,Mode::Terminal,Default::default()).unwrap();
    assert_eq!(g.initial(), &[0]);
    assert_eq!(g.states().len(),n as usize);
    let depth=if ring {n/2} else {n.ilog2() as u64};
    assert_eq!(g.stats().depth as u64,depth);
    for (i,&s) in g.states().iter().enumerate(){
        assert_eq!(s,i as u64);
        let row=g.edges(i);
        let leaf=!ring && s>=n/2;
        assert_eq!(row.len(),if ring || 2*s+2<n {2}else{1});
        for (j,e) in row.iter().enumerate(){
            let a=if leaf {0} else {1+j as u64};
            assert_eq!(e.action,Some(a));
            assert_eq!(e.to as u64,if ring {(s+a)%n} else if leaf {s} else {2*s+a});
        }
    }
    assert!(matches!(g.invariant(|s| *s<n),Verdict::Verified));
    assert!(matches!(g.reach(|s| *s==n),Verdict::Unreachable));
    let Verdict::Witness(t)=g.reach(|s| *s==n-1) else {panic!()};
    assert_eq!(t.prefix.len() as u64,depth);
    assert!(g.replay(&t));
    println!("ok {mode} {n}");
}
