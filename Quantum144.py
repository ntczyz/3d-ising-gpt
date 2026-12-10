"""Rational Collatz certificates for finite-temperature transfer doubling."""
from fractions import Fraction as F
from math import ceil, floor, lcm, prod
from pathlib import Path
import json


def matvec(a, x):
    return [sum(c*v for c,v in zip(row,x)) for row in a]


def perron_interval(a, divisor, steps):
    v = [1]*len(a)
    for _ in range(steps):
        v=matvec(a,v)
    w=matvec(a,v)
    ratios=[F(x,divisor*y) for x,y in zip(w,v)]
    return min(ratios),max(ratios)


def rounded_interval(lo, hi):
    unit=10**8
    return [str(F(floor(lo*unit),unit)),str(F(ceil(hi*unit),unit))]


def check(name, sites, edges, path, steps=50):
    ts=[F(2+(n%3),7) for n in range(len(edges))]
    p=F(2,3)
    kernel={0:F(1)}
    for (a,b),t in zip(edges,ts):
        e=(1<<a)|(1<<b)
        prev=kernel.copy()
        for s,w in prev.items():
            kernel[s^e]=kernel.get(s^e,F(0))+t*w
    even=[s for s in range(1<<sites) if not s.bit_count()%2]
    assert len(kernel)==len(even)
    rational=[[kernel[s^r]*p**(r.bit_count()//2) for r in even] for s in even]
    div=lcm(*(w.denominator for row in rational for w in row))
    m=[[int(w*div) for w in row] for row in rational]
    full=[[sum(m[k][i]*m[k][j] for k in range(len(even))) for j in range(len(even))]
          for i in range(len(even))]
    half_lo,half_hi=perron_interval(m,div,steps)
    full_lo,full_hi=perron_interval(full,div*div,steps)
    gap_lo,gap_hi=full_lo-half_hi**2,full_hi-half_lo**2
    bound=(p*(1-p)*prod(ts[i] for i in path)*sum(t*t for t in ts)/prod(1+t for t in ts))**2
    assert gap_lo>bound>0
    return {"shape":name,"p":str(p),"half_bond_activities":list(map(str,ts)),
            "scale_cleared_gap_interval":rounded_interval(gap_lo,gap_hi),
            "explicit_lower_bound":str(bound),"power_steps":steps}


if __name__=="__main__":
    rows=[check("one bond",2,[(0,1)],[0]),
          check("square",4,[(0,1),(0,2),(1,3),(2,3)],[0,1,2]),
          check("2 by 3",6,[(0,1),(1,2),(3,4),(4,5),(0,3),(1,4),(2,5)],
                [0,1,2,3,4]),
          check("adjacent three-arm centres",6,[(0,1),(0,2),(0,3),(1,4),(1,5)],
                [0,1,2,3,4])]
    Path(__file__).with_suffix(".json").write_text(json.dumps(rows,indent=2)+"\n")
    for row in rows:
        print(row["shape"],row["scale_cleared_gap_interval"],row["explicit_lower_bound"])
