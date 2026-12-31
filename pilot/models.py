"""Compact, simultaneous transitions. No engine dispatch or solver syntax here."""
from terms import Model


def pick(cond, yes, no):
    return ('pick', cond, yes, no)


def eq(a, b):
    return ('eq', a, b)


def lt(a, b):
    return ('lt', a, b)


def add(a, b):
    return ('add', a, b)


def neg(a):
    return eq(a, 0)


def all_of(*items):
    out = 1
    for item in items:
        out = pick(item, out, 0)
    return out


def raft(fault):
    matched, nxt, paused = 's0', 's1', 's2'
    advance = lt(matched, 'i')
    after = pick(advance, 'i', matched)
    index = add('i', 1)
    new_next = pick(lt(nxt, index), index, nxt)
    pause = pick(advance, int(fault), paused)
    valid = all_of(eq(after, pick(lt('i', matched), matched, 'i')),
                   eq(new_next, pick(lt(index, nxt), nxt, index)),
                   eq(advance, neg(eq(after, matched))),
                   eq(pause, all_of(paused, neg(advance))))
    return (3, 5, 1, 0), (after, new_next, pause, neg(valid)), 's3'


def reno(fault):
    cwnd, threshold, fast, rto = 's0', 's1', 's2', 's3'
    timeout = ('mod', 'i', 2)
    half = ('mul', ('div', 'i', 2), 512)
    cut = pick(lt(half, 2048), 2048, half)
    window = add(pick(lt(cut, 65536), cut, 65536), 3072)
    c = pick(timeout, 1024, pick(fast, cwnd, window))
    th = pick(timeout, pick(rto, 0 if fault else threshold, cut),
              pick(fast, threshold, cut))
    f, r = neg(timeout), pick(timeout, 1, rto)
    timeout_ok = all_of(eq(c, 1024), r, neg(f), pick(rto, eq(th, threshold), 1))
    unchanged = all_of(eq(c, cwnd), eq(th, threshold), eq(f, fast), eq(r, rto))
    loss_ok = all_of(f, pick(fast, unchanged, 1))
    valid = all_of(neg(lt(th, 2048)), neg(lt(c, 1024)), pick(timeout, timeout_ok, loss_ok))
    return (2048, 1 << 20, 0, 0, 0), (c, th, f, r, neg(valid)), 's4'


def ring(fault):
    advance = ('mod', add('s0', 1), 4)
    read = pick(eq('s0', 3), 1, advance) if fault else advance
    write = ('mod', add(read, 3), 4)
    cells = tuple(pick(eq(write, j), 'i', f's{j+1}') for j in range(4))
    head = 's4'
    for j in range(3):
        head = pick(eq('s0', j), f's{j+1}', head)
    return (0,)*9, (read, *cells, 's6', 's7', 's8', 'i'), neg(eq(head, 's5'))


FAMILIES = {'raft': raft, 'reno': reno, 'ring': ring}


def build(name, choices, depth, fault):
    return Model(*FAMILIES[name](fault), choices, depth)
