"""Extract one pure Rust step function to the compact transition language.

Contract: a u64 array initialized to zero, one u64 event per transition,
and a nonzero last word indicating failure. Only the documented, standalone
Rust subset is accepted. This parser neither runs Rust nor imports its code.
Compile the same source with rustc before relying on its native semantics.
"""
from dataclasses import dataclass
import re

from terms import LIMIT, Model, upper


_TOKEN = re.compile(r'[ \t\n]+|//[^\n]*|/\*|[A-Za-z_][A-Za-z0-9_]*|'
                    r'[0-9]+(?:u64)?\b|->|==|!=|<=|>=|&&|\|\||[][(){};,:=<>+*/%!]')

_RESERVED = set('''_ as break const continue crate else enum extern false fn for if impl in
let loop match mod move mut pub ref return self Self static struct super trait true type
unsafe use where while async await dyn abstract become box do final macro override priv
typeof unsized virtual yield try gen union raw safe'''.split())

_PREC = {'||': 1, '&&': 2, '==': 3, '!=': 3, '<': 3, '>': 3,
         '<=': 3, '>=': 3, '+': 4, '*': 5, '/': 5, '%': 5}


def _tokens(source):
    if type(source) is not str or not source.isascii() or len(source) > 65536:
        raise ValueError('expected a small ASCII step function')
    source = source.replace('\r\n', '\n')
    if '\r' in source:
        raise ValueError('bare carriage return')
    i = 0
    while i < len(source):
        match = _TOKEN.match(source, i)
        if not match:
            raise ValueError(f'unsupported Rust syntax at offset {i}')
        tok, i = match[0], match.end()
        if tok.startswith(('///', '//!')) or (tok == '/*' and source[i:i+1] in ('!', '*')):
            raise ValueError('attributes and documentation comments are unsupported')
        if tok == '/*':
            level = 1
            while level:
                if i >= len(source):
                    raise ValueError('unterminated block comment')
                pair = source[i:i+2]
                if pair in ('/*', '*/'):
                    level += 1 if pair == '/*' else -1
                    i += 2
                else:
                    i += 1
        elif not tok.isspace() and not tok.startswith('//'):
            yield tok


@dataclass(frozen=True)
class _Expr:
    kind: str
    term: object
    size: int = 1
    height: int = 1
    max_int: int = 0


def _expect(expr, kind):
    if (expr.kind == 'bool') != (kind == 'bool'):
        raise ValueError(f'expected {kind}, got {expr.kind}')
    return expr.term


def _numeric(a, b):
    _expect(a, 'u64')
    _expect(b, 'u64')
    return 'int' if a.kind == b.kind == 'int' else 'u64'


def _make(kind, op, *args):
    # The printers expand shared subexpressions. Bound that work explicitly.
    size = 1 + sum(a.size for a in args)
    height = 1 + max(a.height for a in args)
    if size > 50000 or height > 128:
        raise ValueError('expanded expression too large')
    term = (op, *(a.term for a in args))
    # Rust may default a subexpression containing only unsuffixed integers
    # to i32. Refuse even potentially overflowing defaults. A suffix or a
    # u64 operand can make a larger operation explicit.
    bound = 0
    if kind == 'int':
        a, b = args[-2].max_int, args[-1].max_int
        if op == 'pick':
            bound = max(a, b)
        elif op == 'add':
            bound = a + b
        elif op == 'mul':
            bound = a * b
        elif op == 'div':
            bound = a // b
        else:  # mod
            bound = min(a, b-1)
        if bound > 2**31 - 1:
            raise ValueError('possible overflow of default Rust integer')
    return _Expr(kind, term, size, height, bound)


def _not(a):
    _expect(a, 'bool')
    return _make('bool', 'eq', a, _Expr('bool', 0))


def _binary(op, a, b):
    if op in ('&&', '||'):
        _expect(a, 'bool')
        _expect(b, 'bool')
        yes, no = (b, _Expr('bool', 0)) if op == '&&' else (_Expr('bool', 1), b)
        return _make('bool', 'pick', a, yes, no)
    if op in ('==', '!='):
        _expect(a, b.kind)
        bit = _make('bool', 'eq', a, b)
        return _not(bit) if op == '!=' else bit
    kind = _numeric(a, b)
    if op in ('<', '>', '<=', '>='):
        left, right = (b, a) if op in ('>', '<=') else (a, b)
        bit = _make('bool', 'lt', left, right)
        return _not(bit) if op in ('>=', '<=') else bit
    if op in ('/', '%') and (type(b.term) is not int or b.term <= 0):
        raise ValueError('a positive constant divisor is required')
    return _make(kind, {'+': 'add', '*': 'mul', '/': 'div', '%': 'mod'}[op], a, b)


class _Parser:
    def __init__(self, source):
        self.tokens = iter(_tokens(source))
        self.token = next(self.tokens, None)
        self.bindings = {}

    def take(self, expected=None):
        t = self.token
        if t is None or (expected is not None and expected != t):
            raise ValueError(f'expected {expected or "expression"}, saw {t}')
        self.token = next(self.tokens, None)
        return t

    def name(self):
        name = self.take()
        if not re.fullmatch('[A-Za-z_][A-Za-z0-9_]*', name) or name in _RESERVED:
            raise ValueError('expected an identifier')
        if name in self.bindings or name == getattr(self, 'state', None):
            raise ValueError('name shadowing is unsupported')
        return name

    def number(self):
        t = self.take()
        if not t.isdigit() or len(t) > 6:
            raise ValueError('expected a literal array dimension or index')
        return int(t)

    def array_type(self):
        self.take('[')
        self.take('u64')
        self.take(';')
        n = self.number()
        self.take(']')
        return n

    def atom(self):
        tok = self.take()
        if tok == '(':
            x = self.expr()
            self.take(')')
            return x
        if tok == '!':
            return _not(self.atom())
        if tok == 'if':
            condition = self.expr()
            _expect(condition, 'bool')
            self.take('{')
            yes = self.expr()
            self.take('}')
            self.take('else')
            self.take('{')
            no = self.expr()
            self.take('}')
            _expect(yes, no.kind)
            kind = 'bool' if yes.kind == 'bool' else _numeric(yes, no)
            return _make(kind, 'pick', condition, yes, no)
        if tok in ('true', 'false'):
            return _Expr('bool', int(tok == 'true'))
        if tok == self.state:
            self.take('[')
            index = self.number()
            self.take(']')
            if index >= self.width:
                raise ValueError('array index outside state')
            return _Expr('u64', f's{index}')
        if tok[0].isdigit():
            kind = 'u64' if tok.endswith('u64') else 'int'
            v = int(tok.removesuffix('u64'))
            if v > (LIMIT if kind == 'u64' else 2**31-1):
                raise ValueError('literal outside supported integer range')
            return _Expr(kind, v, max_int=v)
        if tok not in self.bindings:
            raise ValueError(f'unknown or unsupported Rust expression {tok}')
        return self.bindings[tok]

    def expr(self, minimum=1):
        x = self.atom()
        compared = False
        while _PREC.get(self.token, 0) >= minimum:
            op = self.take()
            prec = _PREC[op]
            if prec == 3:
                if compared:
                    raise ValueError('chained comparison')
                compared = True
            x = _binary(op, x, self.expr(prec + 1))
        return x

    def parse(self):
        if self.token == 'pub':
            self.take('pub')
        self.take('fn')
        self.take('step')
        self.take('(')
        self.state = self.name()
        self.take(':')
        self.width = self.array_type()
        if not 1 <= self.width <= 256:
            raise ValueError('state must contain 1 to 256 words')
        self.take(',')
        self.bindings[self.name()] = _Expr('u64', 'i')
        self.take(':')
        self.take('u64')
        self.take(')')
        self.take('->')
        if self.array_type() != self.width:
            raise ValueError('array dimensions must agree')
        self.take('{')
        while self.token == 'let':
            self.take()
            name = self.name()
            self.take('=')
            self.bindings[name] = self.expr()
            self.take(';')
        self.take('[')
        result = []
        for i in range(self.width):
            if i:
                self.take(',')
            result.append(_expect(self.expr(), 'u64'))
        if self.token == ',':
            self.take(',')
        self.take(']')
        self.take('}')
        if self.token is not None:
            raise ValueError('extra source after step')
        return tuple(result)


def extract(source: str, choices: int, depth: int) -> Model:
    """Translate or raise ValueError. Unsupported programs never yield a verdict."""
    if (type(choices) is not int or type(depth) is not int or
            not 1 <= choices <= 4096 or not 0 <= depth <= 256):
        raise ValueError('integer bounds required')
    parser = _Parser(source)
    try:
        updates = parser.parse()
    except RecursionError as e:
        raise ValueError('excessive syntax nesting') from e
    # Rust executes even unused let bindings. Check their intermediate
    # bounds as well as the result expressions over the whole horizon.
    checks = [expr.term for expr in parser.bindings.values()]
    if sum(e.size for e in parser.bindings.values()) > 200000:
        raise ValueError('expanded binding table too large')
    initial = (0,)*parser.width
    bounds = initial
    for _ in range(depth):
        env = {f's{j}': v for j, v in enumerate(bounds)}
        env['i'] = choices - 1
        for expr in checks:
            upper(expr, env)
        bounds = tuple(upper(expr, env) for expr in updates)
    return Model(initial, updates, f's{parser.width-1}', choices, depth)
