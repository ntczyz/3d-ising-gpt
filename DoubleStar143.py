"""Exact double-star transfer from physical edge flips and supported vacuum jets."""
from collections import Counter
from functools import cache
from math import comb
from pathlib import Path
import json

import networkx as nx
from sympy import factor
from Support141 import K, QQ, phase, pressure, u


def orbit(mask, m, n):
    i = (mask & ((1 << m)-1)).bit_count()
    j = ((mask >> m) & ((1 << n)-1)).bit_count()
    b = mask >> (m+n)
    if m == n and i > j:
        i,j = j,i
    return b,i,j


def row_orbits(m, n):
    rows = {}
    masks = range(1 << (m+n+1))
    for p in masks:
        source = orbit(p,m,n)
        count = Counter()
        for q in masks:
            flips = p ^ q
            dw = flips >> (m+n)
            dt = flips.bit_count()-dw
            count[orbit(q,m,n),dt,dw] += 1
        if source in rows:
            assert rows[source] == count
        rows[source] = count
    return rows


@cache
def log_tube(m, n, hmax):
    rows = row_orbits(m,n)
    empty = (0,0,0)
    weights = {s:u**((i+j+(i+b)%2+(j+b)%2)//2) for s in rows for b,i,j in [s]}
    flips = {s:[(q,dt+dw,mult) for (q,dt,dw),mult in row.items() if dt+dw]
             for s,row in rows.items()}
    eig = [K.one]
    logs = [K.zero]
    vec = [{s:K.one if s==empty else K.zero for s in rows}]
    for h in range(1,hmax+1):
        rhs = {s:sum((mult*vec[h-d][q] for q,d,mult in entries if d<=h),K.zero)
               for s,entries in flips.items()}
        eig.append(rhs[empty])
        new = {empty:K.zero}
        for s,w in weights.items():
            if s != empty:
                correction = sum((eig[k]*vec[h-k][s] for k in range(1,h+1)),K.zero)
                new[s] = (w*rhs[s]-correction)/(1-w)
        vec.append(new)
        logs.append(eig[h]-sum((eig[k]*(h-k)*logs[h-k] for k in range(1,h)),
                               K.zero)/h)
    return logs


def independent(h):
    edges = [(0,1),(0,2),(0,3),(1,4),(1,5)]
    if h < 10:
        return K.zero
    if h not in (10,12):
        raise ValueError("Only the minimal ten-flip term and its first correction")
    terms = [None] if h==10 else range(len(edges))
    result = K.zero
    for extra in terms:
        graph = nx.Graph()
        for k,(a,b) in enumerate(edges):
            graph.add_edge(a,b,m=(4 if k==extra else 2))
        result += pressure(graph)
    return result


if __name__ == "__main__":
    hmax = 16
    assert len(row_orbits(2,2)) == 12
    totals = [K.zero for _ in range(hmax+1)]
    for m in range(3):
        for n in range(3):
            w = (-1)**(4-m-n)*comb(2,m)*comb(2,n)
            jets = log_tube(min(m,n),max(m,n),hmax)
            totals = [c+w*j for c,j in zip(totals,jets)]
    output = []
    for h,val in enumerate(totals):
        if h<10 or h%2:
            assert not val
            continue
        if h<=12:
            assert val==independent(h)
        order,alt=phase(val)
        reg=val*(1+u)**order
        leading=reg.numer(-1)/reg.denom(-1)
        output.append({"order":h,"pole_order":order,"leading":str(leading),
                       "alternating_constant":str(alt),"rational":str(factor(val.as_expr()))})
        print(h,order,leading,alt,flush=True)
    Path(__file__).with_suffix(".json").write_text(json.dumps(output,indent=2)+"\n")
