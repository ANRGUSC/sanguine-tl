from local import *
import local
local.CASES=('zero-direct','blood-direct','dev-direct')
ref=json.loads((SG/'pilot/evidence/scale.json').read_text())[0]
with tempfile.TemporaryDirectory() as td:
 r=compare(Path(sys.argv[1]),Path(td),ref,0)
 (ROOT/'opt.json').write_text(json.dumps(dict(results=[r]),indent=2))
