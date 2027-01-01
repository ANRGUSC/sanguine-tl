# Direct import and matched graph kernels

[Paper](paper/paper.pdf) · [LaTeX](paper/paper.tex) · [Experiment guide](ablation/match/README.md) · [Build mode controls](ablation/modes/README.md)

Run pdflatex twice in pilot/paper. From pilot/ablation run python3 match/report.py, python3 match/alloc_report.py, python3 match/cap_report.py and python3 match/rerun.py to regenerate summaries from archived trials. The input tables can be regenerated with the pinned protocol exporters. See [the original construction study](CONSTRUCTION.md) for provenance.

The direct importer reserves storage using the known table sizes. This does not change callback-based exploration. The updated binary matched the capacity-control executable byte for byte. The fresh rerun uses all six orders of Rust CSR, original Blood and updated Blood. Build plus AG plus G fell from 121.84 to 85.72 ms for Raft, stayed near 0.264 ms on clean Malachite and fell from 0.255 to 0.212 ms on faulty Malachite. The matched Rust port is a measurement control and does not implement the general SRTL API.
