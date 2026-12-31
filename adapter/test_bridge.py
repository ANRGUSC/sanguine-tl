import io
import json
import os
import struct
import subprocess
import sys
import tempfile
import shlex
from unittest.mock import patch
import unittest
from pathlib import Path

import bridge


def node(op, left=0, right=0):
    return dict(op=op, name=op, left=left, right=right)


def query(kind, root, fair=False):
    return dict(kind=kind, root=root, fair=[dict(id=2, strong=False)] if fair else [])


def request(version=bridge.SINGLE):
    return dict(version=version, mode="Terminal", limits={}, initial=[0],
                nodes=[node("state"), node("eventually"), node("step"),
                       node("exists", 1), node("always", 3), node("forall", 4)],
                queries=[query("invariant", 0), query("reach", 0), query("recover", 0),
                         query("ltl", 1), query("ltl", 1, True), query("ctlstar", 5)])


ROWS = [dict(truth=[], actions=[dict(name="lose", to=0, truth=[]),
                                dict(name="deliver", to=1, truth=[2])]),
        dict(truth=[0], actions=[])]


def pack(rows):
    states = [[], [0]]
    actions = [dict(name=a["name"], truth=a["truth"]) for a in ROWS[0]["actions"]]
    defs = json.dumps(dict(states=states, actions=actions)).encode()
    ints = []
    for row in rows:
        ints.extend([states.index(row["truth"]), len(row["actions"])])
        for a in row["actions"]:
            ints.extend([actions.index(dict(name=a["name"], truth=a["truth"])), a["to"]])
    return struct.pack("<III", len(rows), len(defs), len(ints)) + defs + struct.pack(f"<{len(ints)}I", *ints)


def stream(*rows):
    return io.BytesIO(b"".join(json.dumps(r).encode() + b"\n" for r in rows))


class Bridge(unittest.TestCase):
    def test_protocols(self):
        for version in (bridge.SINGLE, bridge.BATCH):
            batch = version == bridge.BATCH
            rows = ROWS + [ROWS[0], ROWS[1], ROWS[0]]
            data = io.BytesIO(b"".join(pack([r]) for r in rows)) if batch else stream(*rows)
            c = bridge.Client(request(version), data, io.BytesIO())
            self.assertIsNone(c.explore())
            self.assertEqual(c.stats, dict(states=2, edges=3, depth=1))
            self.assertEqual(list(c.numbers())[:7], [0, 1, 2, 6, 6, 0, 0])
            w = c.decode(c.req["queries"][1], "2 0 1 1 0")
            self.assertEqual(w["trace"]["prefix"][0]["action"], "deliver")
            self.assertEqual(c.decode(c.req["queries"][3], "1 0 0 1 0")["verdict"], "Violated")

    def test_binary_multiblock(self):
        data = io.BytesIO(pack(ROWS))
        c = bridge.Client(request(bridge.BATCH), data, io.BytesIO())
        self.assertEqual(c.fetch(0, 2), ROWS)
        for payload in (pack(ROWS)[:-1], struct.pack("<III", 0, 0, 0)):
            c.inp = io.BytesIO(payload)
            with self.assertRaises(ValueError):
                c.fetch(0, 2)

    def test_zero_product_budget(self):
        for key in ("product_nodes", "product_edges"):
            req = request()
            req["limits"][key] = 0
            req["queries"] = req["queries"][3:]
            c = bridge.Client(req, stream(*ROWS), io.BytesIO())
            self.assertIsNone(c.explore())
            with patch("bridge.subprocess.check_output") as child:
                self.assertEqual(bridge.run_worker(c, "unused"), [bridge.unknown("Product")]*3)
                child.assert_not_called()
                req["queries"].insert(1, query("invariant", 0))
                child.return_value = "0 0 0 0"
                results = bridge.run_worker(c, "unused")
                self.assertEqual([r["verdict"] for r in results],
                                 ["Inconclusive", bridge.VERDICTS[0], "Inconclusive", "Inconclusive"])

    def test_limits(self):
        for key, bound in (("states", 1), ("edges", 2), ("depth", 0)):
            req = request()
            req["limits"][key] = bound
            c = bridge.Client(req, stream(*ROWS), io.BytesIO())
            self.assertEqual(c.explore(), key.title())
        req = request()
        req.update(mode="Tlc", initial=[0, 0], limits=dict(states=2, edges=4, depth=1))
        c = bridge.Client(req, stream(*ROWS), io.BytesIO())
        self.assertIsNone(c.explore())
        self.assertEqual(c.stats["edges"], 4)

    def test_drift_or_bad_lasso(self):
        for row, idx, line in ((ROWS[1], 3, "1 0 0 1 0"), (ROWS[0], 4, "1 0 0 1 0"),
                               (ROWS[0], 3, "1 0 0 1 1"), (ROWS[0], 3, "1 0 0 1 2"),
                               (ROWS[0], 3, "1 0 0 0")):
            c = bridge.Client(request(), stream(*ROWS, row), io.BytesIO())
            c.explore()
            with self.assertRaises(ValueError):
                c.decode(c.req["queries"][idx], line)

    def test_validation(self):
        for q in [query("ltl", 5), query("ctlstar", 2), query("invariant", 1),
                  query("reach", 0, True), query("ltl", -1)]:
            with self.assertRaises(ValueError):
                bridge.validate(dict(request(), queries=[q]))
        with self.assertRaises(ValueError):
            bridge.Client(request(), stream(dict(truth=[2], actions=[])), io.BytesIO()).explore()

    def test_record(self):
        c = bridge.Client(request(bridge.BATCH), io.BytesIO(pack(ROWS[:1]) + pack(ROWS[1:])), io.BytesIO())
        c.explore()
        native = [dict(verdict="Verified") for _ in c.req["queries"]]
        combined = dict(complete=c.stats)
        with tempfile.TemporaryDirectory() as d:
            path = str(Path(d) / "log.json")
            with patch.dict(os.environ, {"SR_RECORD": path, "SR_REPLAY": ""}):
                bridge.record(c, native, {}, combined)
                with self.assertRaises(FileExistsError):
                    bridge.record(c, native, {}, combined)
            with patch.dict(os.environ, {"SR_REPLAY": path, "SR_RECORD": ""}):
                c.req["version"] = bridge.SINGLE
                bridge.record(c, native, {}, combined)
                with self.assertRaises(ValueError):
                    bridge.record(c, [], {}, combined)
                c.rows[0]["actions"].reverse()
                with self.assertRaises(ValueError):
                    bridge.record(c, native, {}, combined)

    @unittest.skipUnless(os.getenv("SANGUINE_WORKER") and os.getenv("FRONTENDS_PYTHON"),
                         "existing frontend required")
    def test_existing_python(self):
        sys.path.insert(0, os.environ["FRONTENDS_PYTHON"])
        try:
            import stateright as sr
        finally:
            sys.path.pop(0)
        with tempfile.TemporaryDirectory() as d:
            shell = Path(d) / "tl-adapter"
            cmd = shlex.join([sys.executable, str(Path(__file__).resolve().with_name("bridge.py")), "--as-tl"])
            shell.write_text("#!/bin/sh\nexec " + cmd + "\n")
            shell.chmod(0o700)
            def run():
                m = sr.Model([False], lambda done: [] if done else [("lose", False), ("deliver", True)])
                ack = sr.atom("done", bool)
                delivery = sr.step("deliver", lambda s,a,t: a == "deliver")
                r = m.check(sr.always_reachable("recovery", bool),
                            sr.ltl("mandatory", ack.eventually()),
                            sr.ltl("fair", ack.eventually(), sr.weak(delivery)),
                            sr.ctlstar("branching", ack.eventually().exists().always().forall()),
                            engine=str(shell))
                self.assertEqual([x.verdict for x in r.results],
                                 ["Verified", "Violated", "Verified", "Verified"])
                m.replay(r.results[1].trace)
            record = str(Path(d) / "recording.json")
            with patch.dict(os.environ, {"SR_RECORD":record, "SR_REPLAY":""}):
                run()
            with patch.dict(os.environ, {"SR_REPLAY":record, "SR_RECORD":""}):
                run()

    def live(self, version, extra):
        req = request(version)
        with subprocess.Popen([sys.executable, str(Path(__file__).with_name("bridge.py")), *extra],
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE) as p:
            bridge.send(p.stdin, req)
            while True:
                msg = json.loads(p.stdout.readline())
                if "expand" not in msg:
                    break
                first = msg["expand"]
                if version == bridge.SINGLE:
                    bridge.send(p.stdin, ROWS[first])
                else:
                    p.stdin.write(pack(ROWS[first:first + msg["count"]]))
                    p.stdin.flush()
            p.stdin.close()
            self.assertEqual(p.wait(timeout=10), 0)
        self.assertEqual(msg["version"], version)
        self.assertEqual(msg["complete"], dict(states=2, edges=3, depth=1))
        return msg

    @unittest.skipUnless(os.getenv("SANGUINE_WORKER"), "native worker required")
    def test_native(self):
        for version in (bridge.SINGLE, bridge.BATCH):
            msg = self.live(version, ["--as-tl"])
            self.assertEqual(msg["backend"], "stateright-tl")
            self.assertEqual(msg["engine"], "sanguine-tl")
            self.assertEqual([r["verdict"] for r in msg["results"]],
                             ["Violated", "Witness", "Verified", "Violated", "Verified", "Verified"])

    @unittest.skipUnless(all(os.getenv(k) for k in ("SANGUINE_WORKER","SRTL_ENGINE","UPSTREAM_ENGINE")),
                         "all three engines required")
    def test_three_engines(self):
        msg = self.live(bridge.BATCH, ["--compare", os.environ["SRTL_ENGINE"],
                                       os.environ["UPSTREAM_ENGINE"]])
        self.assertEqual([r["verdict"] for r in msg["results"]],
                         ["Violated", "Witness", "Verified", "Violated", "Verified", "Inconclusive"])
        self.assertEqual(msg["comparison"][-1],
                         {"sanguine-tl": "Verified", "stateright-tl": "Verified", "stateright":"Inconclusive"})


if __name__ == "__main__":
    unittest.main()
