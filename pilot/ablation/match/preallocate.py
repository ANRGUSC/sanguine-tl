from pathlib import Path
import subprocess
root=Path('stateright-tl/sanguine')
p=root/'core/construction.blood'
src=p.read_text()
a=src.index('    let g: Graph',src.index('pub fn research_direct'))
b=src.index('    let level',a)
fields=['states','offsets','parents','incoming','slots','targets','actions']
r='    let g: Graph<u64, u64> = Graph {\n        roots: 1, depth: 0, complete: true,\n'
for k in fields:
 size='targets.len()' if k in fields[-2:] else 'n + 1' if k=='offsets' else 'n'
 r+='        '+k+': std.Vec.with_capacity<u64>('+size+'),\n'
r+='    }\n'+''.join('    g.'+k+'.push(0u64)\n' for k in fields[:5])
try:
 p.write_text(src[:a]+r+src[b:])
 subprocess.run(['blood','build','--release','bench.protocol.main','-o','../variants/bres'],cwd=root,check=True)
finally:p.write_text(src)
