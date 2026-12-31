"""Pure query encoders and solver codecs. The dispatcher owns witness replay."""
import json
from pathlib import Path
import re
import tempfile

from terms import Model


def bv(n):
    return f'(_ bv{n} 64)'


def smt(e, t):
    if isinstance(e, int):
        return bv(e)
    if isinstance(e, str):
        return f'{e}_{t}'
    op, *args = e
    a, b, *c = [smt(x, t) for x in args]
    if op == 'pick':
        return f'(ite (= {a} {bv(0)}) {c[0]} {b})'
    if op in ('eq', 'lt'):
        symbol = '=' if op == 'eq' else 'bvult'
        return f'(ite ({symbol} {a} {b}) {bv(1)} {bv(0)})'
    fn = dict(add='bvadd', mul='bvmul', div='bvudiv', mod='bvurem')[op]
    return f'({fn} {a} {b})'


def z3(model: Model, run):
    lines = ['(set-logic QF_BV)', '(set-option :produce-models true)']
    for j, value in enumerate(model.initial):
        lines.append(f'(define-fun s{j}_0 () (_ BitVec 64) {bv(value)})')
    for t in range(model.depth):
        lines.extend([f'(declare-const i_{t} (_ BitVec 64))',
                      f'(assert (bvult i_{t} {bv(model.choices)}))'])
        for j, e in enumerate(model.updates):
            lines.append(f'(declare-const s{j}_{t+1} (_ BitVec 64))')
            lines.append(f'(assert (= s{j}_{t+1} {smt(e, t)}))')
    tests = [f'(distinct {smt(model.bad, t)} {bv(0)})' for t in range(model.depth+1)]
    lines.extend(['(assert (or ' + ' '.join(tests) + '))', '(check-sat)'])

    def ask():
        return run('z3', ['-in', '-smt2'], input='\n'.join(lines)+'\n').stdout.strip()

    answer = ask()
    if answer == 'unsat':
        return None
    if answer != 'sat':
        raise ValueError('Z3 did not decide')
    if model.depth == 0:
        return []
    lines.append('(get-value ('+' '.join(f'i_{t}' for t in range(model.depth))+'))')
    raw = ask()
    if not re.fullmatch(r'sat\s*\(\s*(?:\(i_\d+\s+#x[0-9a-fA-F]{16}\)\s*)+\)', raw):
        raise ValueError('invalid Z3 witness')
    pairs = re.findall(r'\(i_(\d+)\s+#x([0-9a-fA-F]{16})\)', raw)
    if [int(t) for t, _ in pairs] != list(range(model.depth)):
        raise ValueError('missing inputs')
    return [int(v, 16) for _, v in pairs]


def tla(e):
    if not isinstance(e, tuple):
        return str(e)
    op, *args = e
    a, b, *c = map(tla, args)
    if op == 'pick':
        return f'(IF {a} # 0 THEN {b} ELSE {c[0]})'
    if op in ('lt', 'eq'):
        sym = '<' if op == 'lt' else '='
        return f'(IF {a} {sym} {b} THEN 1 ELSE 0)'
    sym = dict(add='+', mul='*', div=r'\div', mod='%')[op]
    return f'({a} {sym} {b})'


def manyan(model: Model, run):
    names = [f's{j}' for j in range(len(model.initial))]
    lines = ['---- MODULE Model ----', 'EXTENDS Integers']
    for name in ['input', *names]:
        lines.extend(['VARIABLE', r'  \* @type: Int;', '  '+name])
    lines.append('Init == input = 0')
    lines += [rf'    /\ {s} = {v}' for s, v in zip(names, model.initial)]
    lines.extend([r'Next == \E i \in Int :', rf'    /\ i >= 0 /\ i < {model.choices}',
                  r"    /\ input' = i"])
    lines += [rf"    /\ {s}' = {tla(e)}" for s, e in zip(names, model.updates)]
    lines += [f'Safe == ({tla(model.bad)} = 0)', '====']
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        (path/'Model.tla').write_text('\n'.join(lines)+'\n')
        (path/'Model.cfg').write_text('INIT Init\nNEXT Next\nINVARIANT Safe\n')
        result = run('manyan', ['-symbolic', '-length', str(model.depth), '-run-dir',
                                'out', '-config', 'Model.cfg', 'Model.tla'], cwd=tmp)
        out = result.stdout.strip().splitlines()
        if result.returncode == 0 and out and out[-1] == (
                f'Model checking completed. No error has been found in behaviors of up to {model.depth} steps.'):
            return None
        if result.returncode != 12 or not any(s.startswith('Error: Invariant Safe is violated') for s in out):
            raise ValueError('Manyan did not decide: '+str(out[-2:])[:300])
        trace = json.loads((path/'out/violation.itf.json').read_text())
        steps = trace['states']
        if 'loop' in trace or not 1 <= len(steps) <= model.depth + 1:
            raise ValueError('invalid ITF length')
        if any(s['#meta']['index'] != j for j, s in enumerate(steps)):
            raise ValueError('invalid ITF indices')
        words = [s['input']['#bigint'] for s in steps]
        if any(type(w) is not str or not re.fullmatch(r'[0-9]+', w) for w in words):
            raise ValueError('invalid ITF integer')
        actions = list(map(int, words))
        if actions[0] != 0:
            raise ValueError('invalid ITF root')
        return actions[1:]
