"""Re-tabulate the paired observations with Python 3.10+."""
from pathlib import Path
from statistics import median
import json

HERE = Path(__file__).parent / "evidence"
MODES = ("generic", "dense", "direct")
BUILDS = ("base", "both", "blood")
STAGES = ("build", "ctl_ag", "ltl_g", "build_and_both")

def require(ok, reason):
    if not ok:
        raise ValueError(reason)

def unpack(model, reference, rotation):
    keys = [b+"-"+m for m in MODES for b in BUILDS]
    require(model["order"] == keys[rotation:]+keys[:rotation], "order")
    require(set(model["blocks"]) == set(keys), "variants")
    for k in ("name", "states", "edges", "input_sha256", "ag_sha256", "native"):
        require(model[k] == reference[k], k)
    result = {}
    for key in keys:
        blocks = model["blocks"][key]
        require(len(blocks)==2, "process blocks")
        samples, first = [], []
        for b in blocks:
            require(len(b["trials_ns"])==3, "trials")
            for t in [b["warmup_ns"]]+b["trials_ns"]:
                require(len(t)==4 and sum(t[:3])==t[3] and min(t)>0, "invalid timing")
            samples.extend(b["trials_ns"])
            first.append(b["warmup_ns"][0])
        med = dict(zip(STAGES,map(median,zip(*samples))))
        med["peak_kib"] = max(b["peak_kib"] for b in blocks)
        require(med == model["medians"][key], "median")
        result[key] = [med[k]/1e6 for k in STAGES] + [med["peak_kib"]/1024,
            min(t[-1] for t in samples)/1e6, max(t[-1] for t in samples)/1e6,
            *[v/1e6 for v in first]]
    return result

def main():
    data = json.loads((HERE/"construction.json").read_text())
    old = json.loads((HERE/"storage.json").read_text())
    require(len(old)==len(data["results"])==3 and tuple(data["stages"])==STAGES, "schema")
    for i, (model, reference) in enumerate(zip(data["results"],old)):
        result=unpack(model,reference,4*i)
        print("###",model["name"],"\n")
        print("| Build and method | Build | AG | G | Total | MiB | Total range | First builds |")
        print("|---|---:|---:|---:|---:|---:|---:|---:|")
        for key,(b,a,g,t,r,lo,hi,f1,f2) in result.items():
            print(f"| {key} | {b:.4f} | {a:.4f} | {g:.4f} | {t:.4f} | {r:.1f} | {lo:.4f}–{hi:.4f} | {f1:.4f}, {f2:.4f} |")
        print()
        for build in BUILDS:
            generic,dense,direct=[result[build+'-'+m] for m in MODES]
            print(f"* {build} — generic / dense build {generic[0]/dense[0]:.2f}×, generic / direct build {generic[0]/direct[0]:.2f}×, generic / direct total {generic[3]/direct[3]:.2f}×.")
        print()

if __name__ == '__main__':
    main()
