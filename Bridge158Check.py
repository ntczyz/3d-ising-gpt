"""Exact integer checks of the two-row Bell diagonalization."""
from collections import Counter
from itertools import product
from math import comb, prod
from pathlib import Path
import json
import numpy as np


def pair(a):
    return (1,-1,-1,1)[a]


def sign(d):
    return 1-2*(d&1)


def charge(n,b,rows):
    size = 4**n
    q = np.zeros((size,size),dtype=np.int64)
    for i,r in enumerate(rows):
        z = b
        for j,a in enumerate(r):
            q[i,i ^ (4**(n-j)-1)] += z-pair(a)
            z = pair(a)
        q[i,i] += z
    return q


def bell(w):
    p = 1
    v = np.array([1],dtype=np.int64)
    for d in reversed(w):
        column = [(1 if not a&1 else -pair(d)) if pair(a)==p*sign(d) else 0
                  for a in range(4)]
        v = np.kron(column,v)
        p *= -pair(d)
    return v


def check(n):
    rows = list(product(range(4),repeat=n))
    B = np.stack([bell(w) for w in rows],axis=1)
    assert np.array_equal(B.T @ B, np.eye(4**n,dtype=np.int64)*2**n)
    report=[]
    for b in [-1,1]:
        M = charge(n,b,rows)
        assert np.array_equal(M,M.T)
        ev = [b*prod(-pair(d) for d in w)+sum(sign(d)+sign(d>>1) for d in w)
              for w in rows]
        assert np.array_equal(M @ B,B*np.array(ev,dtype=np.int64))
        expect = {2*n+1-2*k:comb(2*n+1,k) for k in range(2*n+2) if (-1)**k==b*(-1)**n}
        assert Counter(ev)==expect
        assert expect[b]==comb(2*n+1,n)
        report.append(dict(b=b,n=n,dimension=len(rows),multiplicities=expect,
                           fixed=expect[b],determinant=prod(ev)))
    return report


if __name__=='__main__':
    data = [r for n in range(5) for r in check(n)]
    print(len(data))
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
