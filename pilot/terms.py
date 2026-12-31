"""One total transition contract with nonnegative bounded integer terms."""
from dataclasses import dataclass
import re

LIMIT = (1 << 63) - 1


def parse(line, width, state_only=False):
    stack = []
    for t in line.split():
        if t.isdecimal() and int(t) <= LIMIT:
            stack.append(int(t))
        elif (not state_only and t == 'i') or (re.fullmatch(r's(0|[1-9][0-9]*)', t)
                                               and int(t[1:]) < width):
            stack.append(t)
        elif t in ('lt', 'eq', 'add', 'mul', 'mod', 'div', 'pick'):
            k = 3 if t == 'pick' else 2
            if len(stack) < k:
                raise ValueError('operand missing')
            args = stack[-k:]
            del stack[-k:]
            if t in ('div', 'mod') and not (type(args[-1]) is int and args[-1] > 0):
                raise ValueError('expected positive constant divisor')
            stack.append((t, *args))
        else:
            raise ValueError('invalid operand')
    if len(stack) != 1:
        raise ValueError('expected one expression')
    return stack[0]


def upper(e, values):
    if isinstance(e, int):
        return e
    if isinstance(e, str):
        return values[e]
    op, *args = e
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

    @classmethod
    def read(cls, source, choices, depth):
        first, *lines = source.splitlines()
        init = tuple(map(int, first.split()))
        n = len(init)
        if not n or len(lines) != n + 1 or not all(0 <= v <= LIMIT for v in init):
            raise ValueError('invalid transition shape')
        if not (1 <= choices <= 4096 and 0 <= depth <= 256):
            raise ValueError('unsupported bounds')
        updates = tuple(parse(line, n) for line in lines[:-1])
        bad = parse(lines[-1], n, True)
        bounds = init
        for t in range(depth + 1):
            env = {f's{j}': v for j, v in enumerate(bounds)}
            upper(bad, env)
            if t == depth:
                break
            env['i'] = choices - 1
            bounds = tuple(upper(e, env) for e in updates)
        return cls(init, updates, bad, choices, depth)
