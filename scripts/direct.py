from benchmark import sample
import json
import statistics
import platform
import os

out = dict(commit=os.getenv("GITHUB_SHA"), platform=platform.platform(), samples=[])
for mode in ("tree","ring"):
    for n in (10000,100000,1000000):
        rows = {"srtl": [], "sanguine": []}
        engines = [("srtl","./direct/target/release/direct"),("sanguine","./sg-direct")]
        for k in range(6):
            for engine, path in engines[::1 if k%2==0 else -1]:
                x = sample([path, str(n), mode], mode, n)
                x.update(engine=engine, model=mode, trial=k)
                rows[engine].append(x)
                out["samples"].append(x)
        for engine, samples in rows.items():
            print(mode,n,engine,statistics.median(x["wall_ns"] for x in samples)/1e6,"ms",statistics.median(x["peak_kib"] for x in samples),"KiB",flush=True)
with open("direct.json","w") as f:
    json.dump(out,f,indent=2)
