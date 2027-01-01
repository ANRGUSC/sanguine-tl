"""Enumerate every root-reachable 1- and 2-state table with Boolean labels."""
from itertools import product
import subprocess
import sys


def check(binary, edges, labels):
    fields = [len(edges)]
    for row, bit in zip(edges, labels):
        fields.extend([bit, len(row), *row])
    # From a bad root in a two-state graph, AF safe requires the sole
    # successor to be a safe second state. Terminal deadlocks stutter.
    af = labels[0] or (edges[0] == [1] and labels[1])
    expected = [all(labels)] * 3 + [
        all(i not in row for i, row in enumerate(edges)), labels[0], af]
    rows = subprocess.check_output([binary, "plans"],
        input=" ".join(map(str, fields)).encode(), timeout=10).splitlines()
    assert len(rows) == 96, fields
    seen = set()
    for row in rows:
        k, rep, plan, ns, ok = map(int, row.split())
        assert ok == expected[k], (fields, row)
        seen.add((k, rep, plan))
    assert seen == set(product(range(6), range(8), range(2)))


if __name__ == "__main__":
    count = 0
    for n in [1, 2]:
        for mask in range(1 << (n*n)):
            edges = [[j for j in range(n) if mask & (1 << (i*n+j))] for i in range(n)]
            if n == 2 and 1 not in edges[0]:
                continue
            for labels in product(range(2), repeat=n):
                check(sys.argv[1], edges, labels)
                count += 1
    print("Tables validated", count)
