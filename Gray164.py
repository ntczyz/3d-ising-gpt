"""Second DP, using the axis masses derived in the Gray164 proof notes."""
from functools import cache
from math import factorial
from pathlib import Path
import json


def compressed(k):
    side = 1 << k

    @cache
    def dp(state):
        # r bits remain, of which the low m bits form an unbroken suffix.
        depth = 3*k - sum(r for r, m in state)
        if depth == 3*k:
            return ((0,1), (0,1))
        values = [[], []]
        for axis, (r,m) in enumerate(state):
            if not r:
                continue
            # All choices below the first lost bit have the same immediate
            # fee, but differing effects on the remaining suffix.
            for lower in (True,False):
                if (lower and m == 0) or (not lower and r == m):
                    continue
                projected_edges = 0
                no_field = 1
                for a, (_,b) in enumerate(state):
                    deficit = 1 << (k-b+int(a == axis and lower))
                    projected_edges += side-deficit
                    no_field *= side-deficit if b < k else side
                fee, remainder = divmod(projected_edges*side**2 - no_field, 2**(depth+1))
                assert remainder == 0
                fee += int(depth == 0)
                assert fee >= 0
                for t in range(m) if lower else [m]:
                    updated = list(state)
                    updated[axis] = (r-1,t)
                    tails = dp(tuple(sorted(updated)))
                    for dest,(score,num) in zip(values,tails):
                        dest.append((score+fee,num*(1 if lower else r-m)))
        out = []
        for choices, select in zip(values, (min,max)):
            value = select(c for c,num in choices)
            out.append((value,sum(num for c,num in choices if c == value)))
        return tuple(out)

    (lo,lc), (hi,hc) = dp(((k,k),)*3)
    states = dp.cache_info().currsize
    dp.cache_clear()
    assert lo == 1+13*side**3//8-3*side**2
    assert lc == (6 if k == 1 else 6*(factorial(3*k-3)+factorial(3*k-4)))
    assert hi == 2*side**3-3*side**2-3*side+4
    assert hc == 2*3**k*factorial(k)
    return dict(side=side, states=states, minimum=lo, min_orders=lc,
                maximum=hi, max_orders=hc, formula=2*side**3-3*side**2-3*side+4)


if __name__ == '__main__':
    old = json.loads(Path(__file__).with_name('Profile164.json').read_text(encoding='utf8'))
    results = [compressed(k) for k in range(1,11)]
    for a,b in zip(results,old['cubes']):
        for key in ('min','max'):
            assert a[key+'imum'] == b[key]['log2_leaves']
            assert a[key+'_orders'] == b[key]['orders']
    for row in results:
        print(row['side'],row['states'],row['maximum'],row['formula'],row['max_orders'])
    Path(__file__).with_suffix('.json').write_text(json.dumps(results,indent=2)+'\n',encoding='utf8')

