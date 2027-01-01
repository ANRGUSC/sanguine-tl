"""Source translation tests. The separate hosted oracle uses rustc."""
from itertools import product
import os
from pathlib import Path
from unittest import TestCase, skipUnless

from extract import extract
from generic import _step
from planner import check, safety
from projections import raft, malachite, transitions


def program(body):
    return 'pub fn step(s: [u64; 1], x: u64) -> [u64; 1] { ' + body + ' }'


class ExtractionTests(TestCase):
    def test_simultaneous_and_conditional(self):
        source = """
        fn step(before: [u64; 3], event: u64) -> [u64; 3] {
            // A different state layout, names, guards and events.
            let a = before[0] + event * 2;
            let b = event / 2 + before[1] % 3;
            /* Nested /* code */ comments cannot inject updates. */
            let valid = !(a < 3) && b <= 2 || (event != 2 && a > 9);
            let bad = if valid { 0u64 } else { if b >= 1 { 1 } else { 0 } };
            [b, a, bad,]
        }
        """
        m = extract(source.replace('\n','\r\n'), 6, 3)
        for word in product(range(6), repeat=3):
            state = m.initial
            for x in word:
                a, b = state[0] + x*2, x//2 + state[1]%3
                valid = not (a < 3) and b <= 2 or x != 2 and a > 9
                state = _step(m, state, x)
                self.assertEqual(state, (b, a, int(not valid and b >= 1)))
        self.assertEqual(check(m, safety(), backend='bfs')['verdict'], 'violation')

    def test_roundtrip_unseen_counter(self):
        src = program('let ok = x == 0 || false; [if ok { s[0] } else { 1 }]')
        self.assertEqual(check(extract(src, 1, 4), safety())['verdict'], 'safe_through')
        self.assertEqual(check(extract(src, 2, 4), safety())['inputs'], [1])

    def test_reject_unsupported_constructs(self):
        bodies = [
            '[1u32]', '[1usize]', '[0x40]', '[s[1]]', '[s[x]]', '[s[0] - 1]',
            '[if x { 1 } else { 2 }]', '[if true { 1 } else { false }]',
            '[!s[0]]', '[x == 0]', '[x < 1 < 3]', '[x && true]', '[x + false]',
            '[if true == 1 { 0 } else { 1 }]', '[true * 2]', '[x / x]', '[x % 0]',
            'let mut a = 1; [a]', 'let x = 2; [x]', 'let a = s[0]; a = 1; [a]',
            'let a = 1; let a = 2; [a]', 'loop {}', 'return [0];', '[helper(x)]',
            '[x.wrapping_add(1)]', '[unknown]', '[0,1]', '[0];', '/* unfinished',
            '[if true { 1 }]', '[x as u64]', '[s[0] /* a /* b */ ]', '[0] #[attr]',
            '[0] } fn other() { [0]', '[0] } // discard trailing brace\n { [0]',
        ]
        for body in bodies:
            with self.subTest(body=body), self.assertRaises(ValueError):
                extract(program(body), 4, 3)
        for source in (program('[x]')+';', program('[x]').replace('x: u64','s: u64'),
                       program('[x]').replace('-> [u64; 1]', '-> [u64; 2]')):
            with self.assertRaises(ValueError):
                extract(source, 4, 3)

    def test_bounds_enforced_before_search(self):
        for body in ('[2147483647+1]', '[9223372036854775808u64]',
                     'let w = 2147483647+1; [0]', '[x + 9223372036854775807u64]',
                     'let unused = s[0]+9223372036854775807u64; [s[0]+1]',
                     '[if false { x / 0 } else { x }]'):
            with self.subTest(body=body), self.assertRaises(ValueError):
                extract(program(body), 4, 2)
        self.assertEqual(_step(extract(program('[2147483647u64+1]'), 1, 1),
                               (0,), 0), (2147483648,))
        for k, d in ((0,1), (True,1), (1,False), (4097,0), (1,257)):
            with self.assertRaises(ValueError):
                extract(program('[x]'), k, d)
        expansion = 'let a0 = x; ' + ''.join(
            f'let a{i+1} = a{i}+a{i}; ' for i in range(50))
        with self.assertRaises(ValueError):
            extract(program(expansion+'[a50]'), 1, 1)

    @skipUnless(os.getenv('SRTL_ROOT'), 'needs pinned SRTL checkout')
    def test_protocols(self):
        src = Path(os.environ['SRTL_ROOT']) / 'integration/symbolic/direct'
        for build in (raft, malachite):
            for fault in (False, True):
                m = build(fault)
                source = (src/build.__name__/'step.rs').read_text()
                if fault:
                    source = source.replace('let mutant = 0u64;', 'let mutant = 1u64;')
                with self.subTest(name=build.__name__, fault=fault):
                    out = extract(source, m.choices, m.depth)
                    self.assertEqual(transitions(out), transitions(m))
                    self.assertEqual(check(out, safety(), backend='bfs')['verdict'],
                                     'violation' if fault else 'safe_through')
