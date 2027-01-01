import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import Mock, patch

import scale


def output():
    expected = [0, 0, 0, 1, 1, 1]
    return "".join(f"{k} {r} {(r+s)%2} {10+r+s} {ok}\n"
                   for k, ok in enumerate(expected) for r in range(8) for s in range(2)).encode()


class ScaleTests(unittest.TestCase):
    def setUp(self):
        self.g = dict(depth=1, initial=[0], edges=[[1], []], bad=[False, True],
                      native=[0, 1], expanded=1, explore_ms=1)

    def test_oracle_rejects_bad_output(self):
        data = output()
        for malformed in (data[:-24], data + data, data.replace(b"0 0 0", b"0 0 1", 1),
                          data.replace(b"10 0", b"10 1", 1)):
            with self.assertRaises(ValueError):
                scale.plans(malformed, self.g)
        self.g["bad"][0] = True
        with self.assertRaises(ValueError):
            scale.plans(data, self.g)

    @patch("builtins.print")
    def test_compare(self, _print):
        def fake_run(binary, mode, path):
            self.assertEqual(path.read_bytes(), b"2 1 1 1 0 0")
            if mode == "plans":
                return output(), 2
            return ("labels 00\n" + "".join(f"{i} 1 2 3\n" for i in range(4))).encode(), 1

        with tempfile.TemporaryDirectory() as td, patch.object(scale, "run", fake_run):
            tmp = Path(td)
            path = tmp / "table.json"
            path.write_text(json.dumps(self.g))
            hook = Mock(return_value={"verdict": "violation"})
            result = scale.compare(path, tmp, {"srtl": "a", "sanguine": "b"}, hook, 1)
            hook.assert_called_once_with(self.g, tmp)
            self.assertEqual(result["dispatch"]["verdict"], "violation")
            for engine in result["measurements"].values():
                self.assertEqual(engine["median_ns"]["build_and_both"], 6)
                self.assertEqual(len(engine["blocks"]), 2)
                self.assertEqual(engine["queries"]["edge"]["ns"][0], [12, 13])
                self.assertEqual(engine["queries"]["edge"]["ns"][1], [14, 13])
            with self.assertRaises(ValueError):
                scale.compare(path, tmp, {}, hook, 2)
