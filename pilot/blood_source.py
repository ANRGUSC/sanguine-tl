"""Translate a narrow pure Blood step into the scalar IR without executing it."""
import re
from extract import extract


def extract_blood(source, width, choices, depth):
    if type(source) is not str or not source.isascii() or len(source) > 65536:
        raise ValueError("invalid source")
    if type(width) is not int or not 1 <= width <= 256:
        raise ValueError("expected explicit state width")
    lines = [line.strip(' \t') for line in source.replace('\r\n','\n').split('\n') if line.strip(' \t')]
    if len(lines) < 4 or not re.fullmatch(r'namespace [a-z][a-z0-9_]*', lines[0]):
        raise ValueError("one standalone namespace required")
    if lines[1] != 'fn step(s: Vec<u64>, event: u64) -> Vec<u64> {' or lines[-1] != '}':
        raise ValueError("expected standalone vector step")
    body = []
    for line in lines[2:-2]:
        m = re.fullmatch(r'let ([a-z][a-z0-9_]*) = (.+)', line)
        if not m:
            raise ValueError("expected one immutable binding per line")
        name, rhs = m.groups()
        # Single-operation bindings avoid reliance on operator precedence.
        atom = r'(?:s\[[0-9]+\]|[a-z][a-z0-9_]*|[0-9]+u64)'
        simple = rf'{atom}(?: (?:\+|\*|%|==|!=|<=|>=|<|>|&&|\|\|) {atom})?'
        branch = r'if ' + atom + r' \{ ' + simple + r' \} else \{ ' + simple + r' \}'
        if not re.fullmatch(simple, rhs) and not re.fullmatch(branch, rhs):
            raise ValueError("unsupported Blood expression")
        body.append(f"let {name} = {rhs};")
    if not re.fullmatch(r'\[[a-z][a-z0-9_]*(?:, [a-z][a-z0-9_]*)*\]', lines[-2]):
        raise ValueError("expected a vector of local names")
    signature = f'fn step(s: [u64; {width}], event: u64) -> [u64; {width}]'
    return extract(signature + ' { ' + ' '.join(body) + lines[-2] + ' }', choices, depth)
