"""Use a source step as the only model input to the property-aware planner."""
import argparse
import hashlib
import json
from pathlib import Path

from blood_source import extract_blood
from extract import extract
import planner


def check_source(source, choices, depth, request, *, language='rust', width=None,
                 backend='auto', timeout=10.0, atoms=None):
    if language == 'rust' and width is None:
        m = extract(source, choices, depth)
    elif language == 'blood':
        m = extract_blood(source, width, choices, depth)
    else:
        raise ValueError('expected Rust or Blood with an explicit vector width')
    result = planner.check(m, request, backend=backend, timeout=timeout, atoms=atoms)
    return dict(result, language=language, source_sha256=hashlib.sha256(source.encode()).hexdigest())


def main():
    p = argparse.ArgumentParser(description="Bounded G safe. The last state word is the hazard.")
    p.add_argument('path', type=Path)
    p.add_argument('--choices', type=int, required=True)
    p.add_argument('--depth', type=int, required=True)
    p.add_argument('--width', type=int, help='Blood vector length')
    p.add_argument('--backend', choices=['auto','bfs','z3','manyan'], default='auto')
    args = p.parse_args()
    try:
        language = {'.rs':'rust','.blood':'blood'}.get(args.path.suffix)
        source = args.path.read_bytes().decode('ascii')
        r = check_source(source, args.choices, args.depth, planner.safety(),
                         language=language, width=args.width, backend=args.backend)
    except (ValueError, OSError, RecursionError) as e:
        r = dict(verdict='unknown', reason=str(e))
    print(json.dumps(r))
    return {'safe_through':0,'violation':1}.get(r['verdict'],2)


if __name__ == '__main__':
    raise SystemExit(main())
