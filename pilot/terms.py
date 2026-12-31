"""One total transition contract with nonnegative bounded integer terms."""
from dataclasses import dataclass

LIMIT = (1 << 63) - 1


def upper(e, values):
    if isinstance(e, int):
        if not 0 <= e <= LIMIT:
            raise ValueError("constant out of range")
        return e
    if isinstance(e, str):
        return values[e]
    op, *args = e
    if op not in ('lt', 'eq', 'add', 'mul', 'mod', 'div', 'pick') or len(args) != (3 if op == 'pick' else 2):
        raise ValueError('invalid term')
    if op in ('mod', 'div') and not (type(args[-1]) is int and args[-1] > 0):
        raise ValueError('positive constant divisor required')
    a, b, *rest = [upper(x, values) for x in args]
    if op == 'pick':
        return max(b, rest[0])
    if op in ('eq', 'lt'):
        return 1
    if op == 'mod':
        return min(a, b - 1)
    if op == 'div':
        return a // b
    n = a + b if op == 'add' else a * b
    if n > LIMIT:
        raise ValueError('integer and bitvector semantics may diverge')
    return n


@dataclass(frozen=True)
class Model:
    initial: tuple
    updates: tuple
    bad: object
    choices: int
    depth: int

    def __post_init__(self):
        if not self.initial or len(self.updates) != len(self.initial) or not all(
                type(v) is int and 0 <= v <= LIMIT for v in self.initial):
            raise ValueError('invalid state layout')
        if not (1 <= self.choices <= 4096 and 0 <= self.depth <= 256):
            raise ValueError('unsupported bounds')
        bounds = self.initial
        for t in range(self.depth + 1):
            env = {f's{j}': v for j, v in enumerate(bounds)}
            upper(self.bad, env)
            if t == self.depth:
                break
            env['i'] = self.choices - 1
            bounds = tuple(upper(e, env) for e in self.updates)
