# Direct import and matched graph kernels

[Paper](paper/paper.pdf) · [LaTeX](paper/paper.tex) · [Experiment guide](ablation/match/README.md) · [Build mode controls](ablation/modes/README.md)

Run pdflatex twice in pilot/paper. From pilot/ablation run python3 match/report.py, python3 match/alloc_report.py, python3 match/cap_report.py and python3 match/rerun.py to regenerate summaries from archived trials. The input tables can be regenerated with the pinned protocol exporters. See [the original construction study](CONSTRUCTION.md) for provenance.

The direct importer reserves storage using the known table sizes. This does not change callback-based exploration. The updated binary matched the capacity-control executable byte for byte. The fresh rerun uses all six orders of Rust CSR, original Blood and updated Blood. Build plus AG plus G fell from 121.84 to 85.72 ms for Raft, stayed near 0.264 ms on clean Malachite and fell from 0.255 to 0.212 ms on faulty Malachite. The matched Rust port is a measurement control and does not implement the general SRTL API.

## Workload selection and memory diagnostics

[Experiment guide](ablation/predict/README.md) · [Selector](ablation/predict/choose.py) · [Cross-validation results](ablation/predict/scores.txt) · [Threshold experiment](ablation/predict/trim.txt)

With one family held out at a time, the best fixed training configuration always used reserved 16-byte pairs. Geometric mean slowdown against the fastest observed choice was 1.092 for this rule and 1.207 for the regression selector. Clean Malachite import plus AG showed strong sensitivity to glibc threshold settings and minor page faults. The guide separates measured timing, instrumented runs and simulated events. The Linux hardware counter runner requires a host with PMU access.

## Integrated compact backend

[SRTL PR 28](https://github.com/ANRGUSC/stateright-tl/pull/28) adds compact exploration and a separate direct importer. [Reproduction and scope](ablation/production/README.md) · [All 15 tables](ablation/production/results.txt). The integrated implementation retains logical limit checks. Its Malachite timing gap narrowed less under adjusted heap thresholds than the standalone kernel's gap.
