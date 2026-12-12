"""Exact lower bounds over the rationals by reduction of integer rows modulo a prime."""
from itertools import combinations
from pathlib import Path
import json
from Gate165 import cube, mul

P = 65537


def basis(rows, target=None):
    pivots = {}
    for row in rows:
        v = [a % P for a in row]
        for j in range(len(v)):
            k = v[j]
            if not k:
                continue
            if j not in pivots:
                inv = pow(k, -1, P)
                pivots[j] = [(x*inv) % P for x in v]
                break
            v = [(x-k*y) % P for x,y in zip(v,pivots[j])]
        if len(pivots) == target:
            break
    return [tuple(v) for v in pivots.values()]


def star():
    w = cube(1)
    # Root port 0 is unselected. Child ports are fixed at 0 or 1.
    endpoints = [basis(w[j::2]) for j in range(2)]
    assert [len(v) for v in endpoints] == [8,8]
    products = {(0,0):[(1,)]}
    rows = []
    for d in range(8):
        if d:
            for k in range(d+1):
                bit = int(k > 0)
                products[d,k] = basis(mul(a,b) for a in products[d-1,k-bit] for b in endpoints[bit])
        for ports in combinations(range(1,8),d):
            shared = sum(1 << i for i in ports)
            choices = sorted({((shared & m).bit_count(),w[m])
                              for m in range(0,256,2) if any(w[m])})
            saturated = (shared & 138)==138  # neighbors of port 0 are 1,3,7
            target = 12*(d+1)-4-int(saturated)
            actual = len(basis((mul(f,g) for k,f in choices for g in products[d,k]),target))
            rows.append(dict(mask=shared, children=d, saturated=saturated, rank=actual))
        print('degree',d,'ranks',sorted({r['rank'] for r in rows if r['children']==d}),flush=True)
    assert len(rows) == 128
    assert all(r['rank']==12*(r['children']+1)-4-int(r['saturated']) for r in rows)
    assert sum(r['saturated'] for r in rows)==16
    # A child with two missing coefficients and the opposite incoming port.
    # In the cube numbering the antipode of 0 is 5.
    deep = [basis(p for p in w[b::2] if not p[11-10*b]) for b in (0,1)]
    assert all(len(b)==7 for b in deep)
    extra = [len(basis(mul(w[m],g) for m in range(0,256,2)
                       for g in deep[(m>>j)&1])) for j in range(1,8)]
    assert extra == [20]*7
    return dict(stars=rows, antipodal_rank=extra[4], single_child_ranks=extra)


if __name__ == '__main__':
    data = dict(prime=P, rooted_stars=star())
    Path(__file__).with_suffix('.json').write_text(json.dumps(data, indent=2)+'\n',encoding='utf8')
