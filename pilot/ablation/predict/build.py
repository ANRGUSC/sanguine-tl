from pathlib import Path
s=Path('match/kernel.rs').read_text().replace('mode=="reserve"','mode.ends_with("res")')
s=s.replace('if rep==0{println!', '''let mut sum=c;
 for _ in 0..3{let q=Instant::now();let v=ag(black_box(&g),black_box(&goal));sum+=q.elapsed().as_nanos();assert_eq!(v.0,l);}
 if rep==0{println!''').replace('{prop}','{sum}').replace('(l,prop)','(l,_prop)')
Path('predict/bench.rs').write_text(s)
