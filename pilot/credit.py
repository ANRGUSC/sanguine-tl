"""New wide-alphabet control. No model-specific routing rules."""
import json
from pathlib import Path
from models import add, eq, lt, neg, pick
from projections import benchmark, summarize
from terms import Model


def credit(fault):
    # One sender spends a finite grant. A request is clipped to the remaining
    # credit. The mutant accounts the requested amount after a partial send.
    spent, sent = 's0', 's1'
    # Terms have no subtraction. Track the grant already used and the bytes
    # reported independently. The first register is consumed credit.
    used = add(spent, 'i')
    clipped = pick(lt(512, used), 512, used)
    reported = add(sent, 'i') if fault else pick(lt(512, add(sent, 'i')), 512, add(sent, 'i'))
    return Model((0, 0), (clipped, reported), neg(eq('s0', 's1')), 384, 2)


def main():
    records = []
    for fault in (False, True):
        m = credit(fault)
        # Check all distinct source/input pairs at depths zero and one.
        from generic import _step
        for prior in range(384):
            for request in range(384):
                delivered = min(request, 512-prior)
                ref = prior+delivered, prior+(request if fault else delivered)
                if _step(m, (prior,prior), request) != ref:
                    raise ValueError('credit transition mismatch')
        expected = 'violation' if fault else 'safe_through'
        raw = benchmark(m, expected, None)
        for samples in raw.values():
            for r in samples:
                if r['verdict'] == 'violation' and sum(r['inputs']) <= 512:
                    raise ValueError('wrong credit witness')
        record = dict(name='credit', fault=fault, depth=2, transitions=384**2,
                      expected=expected, raw=raw)
        record.update({k:summarize(v) for k,v in raw.items()})
        print('CREDIT',json.dumps(record,separators=(',',':')),flush=True)
        records.append(record)
    Path('pilot-credit.json').write_text(json.dumps(records,indent=2)+'\n')


if __name__ == '__main__':
    main()
