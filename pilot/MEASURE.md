# Paired bounded-safety measurements

Run `python3 pilot/measure.py` from the repository root with the release Blood
worker in `COMPACT`, the release Rust `srtl-symbolic` CLI in `SRTL_CLI`,
and `MANYAN` and `Z3` pointing to the same tools for both. Set `SRTL_ROOT`
to the checkout used to build the CLI to check its HEAD against the
[pinned implementation](https://github.com/ANRGUSC/stateright-tl/tree/4795efe1ca94afbdf5d173bcadcd386b3ed30c96/integration/symbolic).
The runner replaces `measurements-compact.json` with the raw answers, timings
and per-backend summaries.

The ten clean workloads exercise bounded safety of Raft acknowledgment
progress, Reno congestion control and a four-slot FIFO. The three mutants
must expose a fault within the given horizon. Every reported violation,
including every Rust witness, must replay on the concrete Blood implementation.
These component checks do not cover full consensus, CTL or unbounded liveness.

For each workload, each side requests BFS, Manyan, Z3 and automatic selection.
The two sides alternate order. There is one warmup and the reported time is
the median of three further wall-clock samples. Sanguine runs from an existing
Python session and launches the Blood binary. SRTL launches a fresh Rust CLI.
Times include dispatch, subprocesses and each implementation's own validation.
The extra cross-replay and build times are excluded. Compare the same solver
between sides to examine adapter costs. SRTL's CLI BFS interprets expressions
while Blood uses native transitions, so the BFS comparison includes this
difference. The earlier compiled Rust BFS control is a separate experiment.

Each query gets a ten-second budget. A cell with even one unknown, including
warmup, is incomplete and has no reported median. The run rejects incorrect
decisions and missing automatic answers. Each backend must produce at least one
complete clean and one complete mutant pair. Check per-case coverage before
quoting ratios. To assess selection quality, compare automatic time with the
lowest complete forced median on the same side. A short bug probe can beat
all three forced modes. These cases come from known families and are not an
independent test of generalization.

Three additional configurations (Raft and Reno at 2,048 inputs and depth 3,
FIFO at 12 and depth 5) were set aside after the first comparison. Report
them separately. The native BFS performs a limited counterexample probe
before automatic symbolic runs. It cannot establish safety for the larger
problem. The selector never uses the fault switch to choose an engine.
