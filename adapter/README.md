# Using the Stateright frontend bridge

Point the model client at a wrapper like this one, using absolute paths to
the checkout and compiled Blood worker. Make the wrapper executable.

```sh
#!/bin/sh
exec python3 /path/to/adapter/bridge.py --worker /path/to/sanguine-worker --as-tl
```

The bridge speaks [stateright/1 and stateright/2](https://github.com/ANRGUSC/stateright-frontends/blob/main/PROTOCOL.md).
Use `--as-tl` only when a client validates the backend name against
`stateright-tl`. The response always identifies `engine=sanguine-tl`.
By default both fields identify Sanguine-TL.

Append `--compare /path/to/stateright-engine /path/to/stateright-upstream`
to run both Rust checkers over the same ordered rows. The response adds
`comparison`, one verdict map per query on complete graphs. A disagreement
between decisive answers fails the run. An unsupported or limited answer
makes the combined result inconclusive. For instance, upstream cannot
confirm CTL* queries. This checks engine agreement on a shared graph.
It does not test independent transition generation.

The bridge keeps the graph in memory and writes a temporary decimal file
for the worker. Use trusted local clients and binaries with an external
timeout. Set graph and product limits in the model. Use `SR_BATCH` from
1 to 4096 to lower the maximum binary batch. Witness paths trigger fresh
row requests. The bridge checks slots, endpoints and cycle closure, and
evaluates LTL and fairness on returned LTL lassos. A failing CTL* root
or recovery endpoint still needs graph analysis to establish the claim.

Set `SR_RECORD` to a new filename to save normalized serial evidence,
including model labels. The `sanguine` key extends `sr-evidence/1` with
the native report. Comparison mode also writes `tl` and `upstream`.
Set `SR_REPLAY` to an existing file to compare requests, ordered rows,
graph statistics and verdicts on a fresh run. A TL-only recording can
seed a native run. Partial searches compare only the common row prefix.

Run from the repository root with Python 3.9+ and the standard library.

```sh
export SANGUINE_WORKER=/path/to/sanguine-worker
export SRTL_ENGINE=/path/to/stateright-engine
export UPSTREAM_ENGINE=/path/to/stateright-upstream
export FRONTENDS_PYTHON=/path/to/stateright-frontends/python
python3 -m unittest discover -s adapter -v
```

Without these variables, the corresponding integration tests skip.
