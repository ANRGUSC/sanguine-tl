# Bounded safety experiment

Two representations support different questions. Keep a complete stored graph
for CTL, CTL* and LTL. For bounded safety of a total compact transition model,
use the separate experimental dispatcher below. No changes to frontend syntax
or solver dependencies are required for native temporal checks.

## One definition, independent replay

[models.py](models.py) defines the initial tuple, simultaneous updates and
bad-state predicate for each component. [terms.py](terms.py) checks integer
bounds over the requested horizon. The model is restricted to nonnegative
integers with no overflow, constant positive divisors and integer booleans.
[generate.py](generate.py) emits straight-line Blood for explicit search.
[solvers.py](solvers.py) renders the same terms as integer TLA+ for Manyan
and unsigned 64-bit SMT-LIB for Z3. An independent Blood interpreter for the
three component rules validates each reported violation, including short
prefixes. Tests compare generated transitions against this implementation.
Solver success still depends on correct translation and solver behavior.

From the repository root with the pinned Blood SDK run

    python3 pilot/generate.py --check
    blood pkg fetch
    blood build --release --frozen bench.compact.main -o /tmp/compact
    export COMPACT=/tmp/compact
    python3 pilot/dispatch.py raft 4096 4
    python3 pilot/dispatch.py reno 1024 4 --backend z3 --fault
    python3 -m unittest discover -s pilot

Set MANYAN and Z3 to absolute paths for optional forced or automatic use.
The [workflow](../.github/workflows/native.yml) pins both for measurements.
Use --backend bfs, manyan, z3 or auto. In automatic mode a short horizon or
small input alphabet favors explicit search. For at least 512 choices with
depth above one, or a FIFO with at least 12 choices and depth four or more,
first probe up to eight inputs per step for up to four steps. Only a
replayed counterexample can settle the full query in this probe. Otherwise
try Manyan, then Z3, then full BFS. Unknown outcomes may trigger fallback
within one shared time budget. The cap of 500,000 retained BFS states is
not a total memory limit. Safe through a bound says nothing beyond it.

The CLI supports three families and injected controls. It cannot derive
symbolic transitions from arbitrary callbacks. The policy is empirical.
See [component timing](MEASURE.md) and [consensus validation](FIELD.md).
