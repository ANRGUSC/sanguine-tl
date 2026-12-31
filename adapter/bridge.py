#!/usr/bin/env python3
"""Stateright frontend transport and independent replay for Sanguine-TL."""
import argparse
import json
import os
import struct
import subprocess
import sys
import tempfile

SINGLE, BATCH = "stateright/1", "stateright/2"
OPS = ("state step not next always eventually and or implies until weak_until "
       "release leads_to exists forall").split()
KINDS = "invariant reach recover ltl ctlstar".split()
VERDICTS = "Verified Violated Witness Unreachable Inconclusive".split()
BINARY = set(OPS[6:13])


def require(ok, why):
    if not ok:
        raise ValueError(why)


def uint(x):
    require(type(x) is int and 0 <= x < 2**64, "expected unsigned integer")
    return x


def array(x):
    require(isinstance(x, list), "expected list")
    return x


def validate(req):
    require(req["version"] in (SINGLE, BATCH), "bad protocol")
    require(req["mode"] in ("Terminal", "Tlc"), "bad mode")
    for key, value in req["limits"].items():
        require(key in ("states", "edges", "depth", "product_nodes", "product_edges"),
                "unknown limit")
        if value is not None:
            uint(value)
    roots = 0
    for x in array(req["initial"]):
        require(uint(x) <= roots, "non-dense initial IDs")
        roots += int(x == roots)
    require(roots and array(req["queries"]), "no roots or queries")
    linear, path, state = [], [], []
    for i, n in enumerate(array(req["nodes"])):
        op, a, b = n["op"], uint(n["left"]), uint(n["right"])
        require(op in OPS and isinstance(n["name"], str), "invalid node")
        if op in ("state", "step"):
            require(n["name"], "empty atom name")
            flags = True, op == "state", op == "state"
        else:
            require(a < i and (op not in BINARY or b < i), "invalid operand")
            if op in ("exists", "forall"):
                flags = False, path[a], path[a]
            elif op in BINARY:
                flags = (linear[a] and linear[b], path[a] and path[b],
                         op in ("and", "or", "implies") and state[a] and state[b])
            else:
                flags = linear[a], path[a], op == "not" and state[a]
        linear.append(flags[0])
        path.append(flags[1])
        state.append(flags[2])
    for q in req["queries"]:
        kind, i = q["kind"], uint(q["root"])
        require(kind in KINDS and i < len(state), "invalid query")
        for f in array(q["fair"]):
            require(type(f["strong"]) is bool and uint(f["id"]) < len(state)
                    and req["nodes"][f["id"]]["op"] == "step", "invalid fairness")
        if kind == "ctlstar":
            require(state[i], "CTL* needs a state formula")
        elif kind == "ltl":
            require(linear[i], "invalid LTL")
        else:
            require(req["nodes"][i]["op"] == "state" and not q["fair"], "invalid direct query")
    return roots


def send(out, obj):
    out.write(json.dumps(obj, separators=(",", ":")).encode() + b"\n")
    out.flush()


def exact(inp, n):
    parts = bytearray()
    while n:
        part = inp.read(min(n, 65536))
        require(part, "truncated block")
        parts.extend(part)
        n -= len(part)
    return parts


class Client:
    def __init__(self, req, inp, out):
        self.req, self.inp, self.out = req, inp, out
        self.roots = validate(req)
        self.states, self.actions, self.rows, self.offsets = [], [], [], [0]
        self.batch = min(int(os.getenv("SR_BATCH", "4096")), 4096)
        require(self.batch > 0, "invalid SR_BATCH")

    def truth(self, ids, op):
        nodes = self.req["nodes"]
        for i in array(ids):
            require(uint(i) < len(nodes) and nodes[i]["op"] == op, "invalid truth ID")
        return ids

    def action(self, a):
        require(isinstance(a["name"], str) and a["name"], "invalid action")
        return dict(name=a["name"], truth=self.truth(a["truth"], "step"))

    def fetch(self, start, count):
        msg = dict(version=self.req["version"], expand=start)
        if msg["version"] == SINGLE:
            send(self.out, msg)
            r = json.loads(self.inp.readline())
            return [dict(truth=self.truth(r["truth"], "state"),
                         actions=[dict(self.action(a), to=uint(a["to"])) for a in array(r["actions"])])]
        send(self.out, dict(msg, count=count))
        n, size, words = struct.unpack("<III", exact(self.inp, 12))
        require(1 <= n <= count, "invalid block count")
        if size:
            defs = json.loads(exact(self.inp, size))
            self.states.extend(self.truth(t, "state") for t in array(defs["states"]))
            self.actions.extend(self.action(a) for a in array(defs["actions"]))
        data = exact(self.inp, words * 4)
        rows, pos = [], 0
        for _ in range(n):
            source, degree = struct.unpack_from("<II", data, pos)
            pos += 8
            row = dict(truth=self.states[source], actions=[])
            require(pos + 8 * degree <= len(data), "truncated row")
            for _ in range(degree):
                kind, to = struct.unpack_from("<II", data, pos)
                pos += 8
                row["actions"].append(dict(self.actions[kind], to=to))
            rows.append(row)
        require(pos == len(data), "trailing block data")
        return rows

    def explore(self):
        limits = {k: v for k, v in self.req["limits"].items() if v is not None}
        cap = limits.get("states", 2**64)
        if self.roots > cap:
            return "States"
        depths = [0] * self.roots
        batch, edges = 1, 0
        while len(self.rows) < len(depths):
            rows = self.fetch(len(self.rows), min(batch, cap - len(self.rows)))
            batch = min(2 * batch, self.batch)
            for row in rows:
                i = len(self.rows)
                require(i < len(depths), "unreachable row")
                for a in row["actions"]:
                    require(a["to"] <= len(depths), "non-dense target ID")
                    if a["to"] == len(depths):
                        if depths[i] >= limits.get("depth", 2**64):
                            return "Depth"
                        if len(depths) >= cap:
                            return "States"
                        depths.append(depths[i] + 1)
                degree = len(row["actions"])
                edges += degree + int(not degree or self.req["mode"] == "Tlc")
                if edges > limits.get("edges", 2**64):
                    return "Edges"
                self.offsets.append(self.offsets[-1] + degree)
                self.rows.append(row)
        self.stats = dict(states=len(depths), depth=depths[-1], edges=edges)
        return None

    def numbers(self, queries=None):
        req = self.req
        if queries is None:
            queries = req["queries"]
        yield from (int(req["mode"] == "Tlc"), self.roots, len(self.rows), len(req["nodes"]),
                    len(queries), req["limits"].get("product_nodes") or 0,
                    req["limits"].get("product_edges") or 0)
        for row in self.rows:
            yield len(row["truth"])
            yield from row["truth"]
            yield len(row["actions"])
            for a in row["actions"]:
                yield a["to"]
                yield len(a["truth"])
                yield from a["truth"]
        for n in req["nodes"]:
            yield from (OPS.index(n["op"]), n["left"], n["right"])
        for q in queries:
            yield from (KINDS.index(q["kind"]), q["root"], len(q["fair"]))
            for a in q["fair"]:
                yield from (a["id"], int(a["strong"]))

    def trace(self, start, prefix, cycle):
        require(start < self.roots, "unknown witness root")
        cur = start
        tr = dict(start=start, prefix=[], cycle=[])
        for name, hops in (("prefix", prefix), ("cycle", cycle)):
            anchor = cur
            for e in hops:
                if e == self.offsets[-1]:
                    require(not self.rows[cur]["actions"] or self.req["mode"] == "Tlc",
                            "invalid silent transition")
                    hop = dict(slot=-1, action="", to=cur)
                else:
                    require(self.offsets[cur] <= e < self.offsets[cur + 1], "edge at wrong source")
                    slot = e - self.offsets[cur]
                    a = self.rows[cur]["actions"][slot]
                    hop = dict(slot=slot, action=a["name"], to=a["to"])
                tr[name].append(hop)
                cur = hop["to"]
            if name == "cycle":
                require(cur == anchor, "open lasso")
        return tr

    def decode(self, query, line):
        xs = [uint(int(s)) for s in line.split()]
        status, start, plen = xs[:3]
        require(plen + 4 <= len(xs) and len(xs) == plen + 4 + xs[3 + plen], "bad worker frame")
        prefix, cycle = xs[3:3 + plen], xs[4 + plen:]
        kind = query["kind"]
        verdict = VERDICTS[status]
        require(status == 4 or ((kind == "reach") == (status in (2, 3))), "wrong verdict kind")
        if status == 4:
            return unknown("Blood worker inconclusive (budget or unsupported query)")
        result = dict(verdict=verdict)
        if status in (1, 2):
            result["trace"] = self.trace(start, prefix, cycle)
            self.replay(query, result["trace"])
        else:
            require(not prefix and not cycle, "unexpected worker trace")
        return result

    def replay(self, query, tr):
        cur = uint(tr["start"])
        require(cur < self.roots, "not an initial state")
        states, steps = [], []
        for part in ("prefix", "cycle"):
            anchor = cur
            for hop in array(tr[part]):
                states.append(cur)
                actions = self.rows[cur]["actions"]
                slot = hop["slot"]
                require(type(slot) is int and -1 <= slot < len(actions), "bad slot")
                if slot == -1:
                    require(not actions or self.req["mode"] == "Tlc", "bad stutter")
                    a = dict(name="", to=cur, truth=[])
                else:
                    a = actions[slot]
                require(hop["action"] == a["name"] and uint(hop["to"]) == a["to"], "changed path")
                steps.append(a["truth"])
                cur = hop["to"]
            if part == "cycle":
                require(anchor == cur, "non-closing cycle")
        for s in dict.fromkeys(states + [cur]):
            require(self.fetch(s, 1)[0] == self.rows[s], "changed row on replay")
        kind = query["kind"]
        if kind == "ltl":
            require(tr["cycle"], "missing LTL cycle")
            self.check_lasso(query, states, steps, len(tr["prefix"]))
        elif kind == "ctlstar":
            require((tr["cycle"] and query["fair"]) or (not states), "invalid branching evidence")
        else:
            require(not tr["cycle"], "cycle on direct query")
            require((query["root"] in self.rows[cur]["truth"]) == (kind == "reach"),
                    "incorrect direct witness endpoint")

    def check_lasso(self, query, states, steps, first):
        for f in query["fair"]:
            bit = f["id"]
            active = [any(bit in a["truth"] for a in self.rows[s]["actions"])
                      for s in states[first:]]
            if (any if f["strong"] else all)(active):
                require(any(bit in t for t in steps[first:]), "unfair cycle")
        rows = []
        for i, node in enumerate(self.req["nodes"][:query["root"] + 1]):
            op = node["op"]
            if op in ("state", "step"):
                rows.append([i in (self.rows[s]["truth"] if op == "state" else steps[j])
                             for j, s in enumerate(states)])
                continue
            a = rows[node["left"]]
            b = rows[node["right"]] if op in BINARY else None
            if op == "not":
                vals = [not v for v in a]
            elif op == "next":
                vals = a[1:] + [a[first]]
            elif op in ("exists", "forall"):
                vals = [False] * len(states)  # unrelated to any validated LTL root
            elif op in ("and", "or", "implies"):
                vals = [x and y if op == "and" else x or y if op == "or" else not x or y
                        for x, y in zip(a, b)]
            elif op == "leads_to":
                eventual = fold(first, [True] * len(states), b, False)
                vals = [not x or y for x, y in zip(a, eventual)]
                vals = [not v for v in fold(first, [True]*len(states), [not v for v in vals], False)]
            elif op in ("eventually", "always"):
                neg = op == "always"
                vals = [x != neg for x in fold(first, [True]*len(states), [x != neg for x in a], False)]
            elif op == "release":
                vals = [not x for x in fold(first, [not v for v in a], [not v for v in b], False)]
            else:
                vals = fold(first, a, b, op == "weak_until")
            rows.append(vals)
        require(not rows[query["root"]][0], "lasso does not refute formula")


def fold(first, left, right, greatest):
    """One backward cycle fixes the monotone Boolean boundary, then label the path."""
    row = [False] * len(left)
    after = greatest
    for start in (first, 0):
        for i in range(len(row) - 1, start - 1, -1):
            after = row[i] = right[i] or (left[i] and after)
    return row


def unknown(reason):
    return dict(verdict="Inconclusive", reason=reason)


def run_worker(client, worker):
    # Blood uses zero for unlimited. Never send a zero-budget product to it.
    queries = client.req["queries"]
    zero = any(client.req["limits"].get(k) == 0 for k in ("product_nodes", "product_edges"))
    pending = [(i, q) for i, q in enumerate(queries)
               if not (zero and q["kind"] in ("ltl", "ctlstar"))]
    results = [unknown("Product") for _ in queries]
    if not pending:
        return results
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "queries.txt")
        with open(path, "w", encoding="ascii") as stream:
            stream.writelines(f"{x}\n" for x in client.numbers([q for _, q in pending]))
        lines = subprocess.check_output([worker, path], text=True).splitlines()
    require(len(lines) == len(pending), "wrong worker result count")
    for (i, q), line in zip(pending, lines):
        results[i] = client.decode(q, line)
    return results


def reference(client, exe, backend):
    """Serve the Rust reference process the very same dense graph."""
    req = dict(client.req, version=SINGLE)
    env = {k: v for k, v in os.environ.items() if k not in ("SR_RECORD", "SR_REPLAY")}
    with subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE, env=env) as child:
        try:
            send(child.stdin, req)
            while True:
                msg = json.loads(child.stdout.readline())
                require(msg["version"] == SINGLE, "reference protocol mismatch")
                if "expand" not in msg:
                    break
                send(child.stdin, client.rows[uint(msg["expand"])])
            child.stdin.close()
            require(not child.stdout.read() and child.wait() == 0, "reference failed")
        finally:
            if child.poll() is None:
                child.kill()
    require(msg["backend"] == backend, "wrong reference engine")
    require(len(msg["results"]) == len(req["queries"]), "reference count mismatch")
    require(all(msg["complete"][k] == v for k, v in client.stats.items()), "graph mismatch")
    for q, r in zip(req["queries"], msg["results"]):
        verdict = r["verdict"]
        require(verdict in VERDICTS, "unknown reference verdict")
        if verdict in ("Violated", "Witness"):
            client.replay(q, r["trace"])
    return msg["results"]


def compare(client, results, engines):
    peers = {name: reference(client, path, name) for path, name in
             zip(engines, ("stateright-tl", "stateright"))}
    evidence = []
    for i, result in enumerate(results):
        row = {"sanguine-tl": result["verdict"]}
        row.update({name: rs[i]["verdict"] for name, rs in peers.items()})
        require(len(set(row.values()) - {"Inconclusive"}) <= 1,
                f"query {i} disagreement {row}")
        evidence.append(row)
        if "Inconclusive" in row.values():
            results[i] = unknown("Incomplete comparison " + json.dumps(row))
    return evidence, peers


def record(client, native, peers, combined):
    """Normalize both transports to serial rows. Never overwrite a recording."""
    save, check = os.getenv("SR_RECORD"), os.getenv("SR_REPLAY")
    if not (save or check):
        return
    request = dict(client.req, version=SINGLE)
    data = {"format": "sr-evidence/1", "request": request,
            "rows": client.rows, "differences": []}
    for key, backend, results in [("sanguine", "sanguine-tl", native),
                                  ("tl", "stateright-tl", peers.get("stateright-tl")),
                                  ("upstream", "stateright", peers.get("stateright"))]:
        if results is not None:
            data[key] = dict(version=SINGLE, backend=backend, results=results)
            if "complete" in combined:
                data[key]["complete"] = combined["complete"]
    if check:
        with open(check, encoding="utf-8") as stream:
            old = json.load(stream)
        require(old["format"] == data["format"] and old["request"] == request,
                "recorded request changed")
        # An old single-engine TL recording can seed a native comparison.
        if "sanguine" not in old:
            old["sanguine"] = old["tl"]
        n = min(len(old["rows"]), len(client.rows))
        complete = "complete" in combined
        require(old["rows"] == client.rows if complete else old["rows"][:n] == client.rows[:n],
                "recorded rows changed")
        for key in ("sanguine", "tl", "upstream"):
            if key in data:
                require(("complete" in old[key]) == complete, "graph completeness changed")
                if complete:
                    require(all(old[key]["complete"][k] == v for k,v in client.stats.items()),
                            "graph statistics changed")
                require([r["verdict"] for r in data[key]["results"]] ==
                        [r["verdict"] for r in old[key]["results"]], "recorded verdict changed")
    if save:
        with open(save, "x", encoding="utf-8") as stream:
            json.dump(data, stream, separators=(",", ":"))
            stream.write("\n")


def execute(req, inp, out, args):
    client = Client(req, inp, out)
    report = dict(version=req["version"], engine="sanguine-tl",
                  backend="stateright-tl" if args.as_tl else "sanguine-tl")
    reason = client.explore()
    peers = {}
    if reason:
        native = report["results"] = [unknown(reason) for _ in req["queries"]]
    else:
        report["complete"] = client.stats
        native = run_worker(client, args.worker)
        report["results"] = list(native)
        if args.compare:
            report["comparison"], peers = compare(client, report["results"], args.compare)
    record(client, native, peers, report)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--worker", default=os.getenv("SANGUINE_WORKER", "sanguine-worker"))
    parser.add_argument("--compare", nargs=2, metavar=("TL", "UPSTREAM"))
    parser.add_argument("--as-tl", action="store_true",
                        help="accept the TL client slot while retaining engine=sanguine-tl")
    args = parser.parse_args()
    inp, out = sys.stdin.buffer, sys.stdout.buffer
    report = execute(json.loads(inp.readline()), inp, out, args)
    send(out, report)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, TypeError, KeyError, IndexError, AttributeError, OSError,
            struct.error, subprocess.CalledProcessError) as exc:
        sys.exit(f"sanguine bridge failed: {exc}")
