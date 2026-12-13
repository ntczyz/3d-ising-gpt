"""Independent check of the shell gain. No import of the shell transfer
or its graph builder. Enumerate the full, unpruned lexicographic graph.
Each edge is visited once, retaining odd degrees at the frontier.
"""
from itertools import product
from pathlib import Path
from collections import defaultdict
from math import comb
from fractions import Fraction
import json

root=Path(__file__).resolve().parent

def poly(radius,origin,deg):
    pts=[a for a in product(range(-radius,radius+1),repeat=3)
         if sum(abs(c) for c in a)<=radius and
         (a<(0,0,0) or (origin and a==(0,0,0)))]
    pts.sort(key=lambda a:(a[0]-a[1]-a[2],a[1],a[2]))
    edges=[(i,j) for i,x in enumerate(pts) for j in range(i+1,len(pts))
           if sum(abs(u-v) for u,v in zip(x,pts[j]))==1]
    # Counts in degree d never exceed C(number of edges,d).
    bits=max(comb(len(edges),d) for d in range(2*deg+1)).bit_length()
    mask=(1<<((2*deg+1)*bits))-1
    out=defaultdict(list)
    for i,j in edges:out[i].append(j)
    frontier={0:1}
    for i in range(len(pts)):
        for j in out[i]:
            flip=(1<<i)|(1<<j)
            updated=frontier.copy()
            for code,v in frontier.items():
                shifted=(v<<bits)&mask
                if shifted:
                    key=code^flip
                    updated[key]=updated.get(key,0)+shifted
            frontier=updated
        frontier={s:v for s,v in frontier.items() if not s&(1<<i)}
    assert list(frontier)==[0]
    coeff=[(frontier[0]>>(n*bits))&((1<<bits)-1) for n in range(2*deg+1)]
    assert not any(coeff[1::2])
    return coeff[::2]

def quotient(a,b):
    assert b[0]==1
    ans=[]
    for n,c in enumerate(a):
        ans.append(c-sum(b[k]*ans[n-k] for k in range(1,n+1)))
    return ans

def square_count(r):
    # Count the squares in the past without the origin meeting the new layer.
    total=0
    for x in product(range(-r,r+1),repeat=3):
        for i,j in [(0,1),(0,2),(1,2)]:
            sq=[tuple(u+a*(k==i)+b*(k==j) for k,u in enumerate(x))
                for a,b in product(range(2),repeat=2)]
            if max(sq)<(0,0,0) and max(sum(map(abs,y)) for y in sq)==r:
                total+=1
    return total

def main():
    shell=json.loads((root/'Shell182.json').read_text())
    last=max(map(int,shell))
    degree=last+2
    A={};B={};D={}
    for m in range(1,last+1):
        A[m]=poly(m,True,degree)
        B[m]=poly(m,False,degree)
        D[m]=quotient(A[m],B[m])
    assert D[1]==[1]+[0]*degree
    rows=[]
    for m in range(2,last+1):
        ratio=quotient(D[m],D[m-1])
        assert ratio[:m]==[1]+[0]*(m-1)
        expected=ratio[m:m+3]
        assert expected==shell[str(m)], (m,expected,shell[str(m)])
        v=quotient(B[m],B[m-1])
        squares=square_count(m)
        assert v[:3]==[1,0,squares]
        u2=expected[2]+squares*expected[0]
        if m in (3,4): assert u2=={3:305,4:10597}[m]
        third=Fraction(expected[2])- (Fraction(expected[0]**2,2) if m==2 else 0)
        print(m,expected,'squares',squares,'raw',u2,'log third',third,flush=True)
        rows.append(dict(m=m,gain=expected,squares=squares,raw_third=u2,log_third=str(third)))
    record=dict(method='edge inclusion on unpruned graphs, integer coefficients in q=t^2',
                A=A,B=B,D=D,checks=rows)
    (root/'Check182.json').write_text(json.dumps(record,indent=2)+'\n')
if __name__=='__main__':main()
