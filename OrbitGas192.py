"""Compute spin occupation coefficients on Z^n by local site deletion.
Finite memory at fixed interaction order, exact signed-permutation reduction.
No use of polygon weights in generating the numbers.
"""
from functools import cache
from math import comb
from pathlib import Path
from Gas192 import fit,occupancy,multiply
from Branch192 import at_four
from Cavity192 import axis
import sys,json
root=Path(__file__).resolve().parent

def graph(n,M):
    steps=[tuple((2*b-1)*int(i==j) for j in range(n)) for i in range(n) for b in (0,1)]
    z=(0,)*n
    def go(hist,m):
        if not m:return 0
        # Each deleted vertex carries a mask of its earlier directions in its own
        # neighbor product. Keep it only within the remaining step budget.
        rec=[]
        for p,mask in hist:
            d=sum(map(abs,p))
            if d>m:continue
            if d>=m-1:
                mask=mask & sum(1<<(2*i+(a<0)) for i,a in enumerate(p) if a)
            rec.append((p,mask))
        cols=[]
        for i in range(n):
            plus=tuple((p[i],(s>>(2*i))&3) for p,s in rec)
            minus=tuple((-a,(b>>1)|((b&1)<<1)) for a,b in plus)
            cols.append(min(plus,minus))
        return visit(m,tuple(sorted(cols)))
    nodes=[(0,0,())]
    @cache
    def visit(m,cols):
        rec=[]
        for row in zip(*cols):
            rec.append((tuple(x for x,y in row), sum(b<<(2*i) for i,(a,b) in enumerate(row))))
        taboo={p for p,_ in rec}
        assert z not in taboo
        h=0
        for p,mask in rec:
            if sum(map(abs,p))==1:h+=bool(mask&(1<<(steps.index(p)^1)))
        children=[]
        for i,step in enumerate(steps):
            if step in taboo:continue
            new=tuple((tuple(x-y for x,y in zip(p,step)),s) for p,s in rec+[(z,(1<<i)-1)])
            children.append(go(new,m-1))
        nodes.append((m,h,tuple(children)))
        return len(nodes)-1
    last=go((),M)
    assert last==len(nodes)-1
    return nodes

def evaluate(nodes,a):
    answers=[[a]]
    for m,h,children in nodes[1:]:
        t=[comb(h,i) for i in range(m+1)]
        for j in children:
            t=multiply(t,[1]+answers[j])
        p=[a]
        for k in range(1,m+1):
            p.append(a*(t[k]-sum(t[i]*p[k-i] for i in range(1,k+1))))
        answers.append(p)
    return answers[-1]

def compute(n,m):
    nodes=graph(n,m)
    print('dim',n,'order',m,'nodes',len(nodes),flush=True)
    vals=[evaluate(nodes,a) for a in range(2*m+2)]
    return len(nodes),[fit([r[i] for r in vals[:2*i+2]]) for i in range(m+1)]

def extract(A,j,m):
    row=[0]*(2*m+2)
    for n in range(1,j+1):
        for i,v in enumerate(A[n][1][m]):
            row[i]+=(-1)**(j-n)*comb(j,n)*v
    return row

def build(d):
    if not __debug__:raise RuntimeError('assertions required')
    M=d+4
    gas=json.loads((root/'Gas192.json').read_bytes())['bulk']
    br=json.loads((root/'Branch192.json').read_bytes())['direct']
    A={n:compute(n,M) for n in range(1,d+1)}
    checks=0
    for j in range(1,d+1):
        if j<=3:assert A[j][1][:7]==gas[str(j)]['density']
        for m in range(1,j+5):
            a=extract(A,j,m)
            if j<=3 and m==j+4:assert a==br[j-1]['density']
            for k in range(1,2*m+3):
                e=at_four(j,k) if m==j+4 else axis(j,k,m)
                assert sum(e)==occupancy(a,k),(j,m,k,e,occupancy(a,k))
                checks+=1
    return dict(checks=checks,density=A)

if __name__=='__main__':
    d=next((int(s) for s in sys.argv[1:] if s.isdigit()),5)
    r=build(d)
    print('checks',r['checks'])
    out=root/('AxisGas'+str(d)+'-192.json')
    blob=(json.dumps(r,indent=2)+'\n').encode()
    if '--init' in sys.argv[1:] and not out.exists():out.write_bytes(blob)
    if out.read_bytes()!=blob:raise ValueError('axis density changed')
