"""Direct enumeration on an octahedral lexicographic past. No pressure table."""
from itertools import product, permutations
from fractions import Fraction as Q
from math import comb
import json
from pathlib import Path
root = Path(__file__).resolve().parent
O=(0,0,0)
def graph(R):
    v={q for q in product(range(-R,R+1),repeat=3) if q<=O and sum(map(abs,q))<=R}
    g={q:set() for q in v}
    for q in v:
        for i in range(3):
            y=tuple(a+(i==j) for j,a in enumerate(q))
            if y in v:
                g[y].add(q)
                g[q].add(y)
    todo=list(v)
    while todo:
        x=todo.pop()
        if x in g and len(g[x])<2:
            for y in g.pop(x):
                g[y].remove(x)
                todo.append(y)
    return g

def width(g,order):
    active=set()
    past=set()
    w=0
    for x in order:
        past.add(x)
        active.update(g[x]-past)
        active.discard(x)
        w=max(w,len(active))
    return w

def find_order(g):
    trials=[]
    for i,j,k in permutations(range(3)):
        for a,b in product((-1,0,1),repeat=2):
            def score(q):
                return (q[i]+a*q[j]+b*q[k],q[j],q[k])
            o=sorted(g,key=score)
            trials.extend((o,o[::-1]))
    return min(trials,key=lambda o:width(g,o))


def even(g,order,skip=False):
    # Traces of the partial edge set modulo 2 on vertices still to be processed.
    # Coefficients count subsets. The radix is larger than all possible counts.
    M=sum(map(len,g.values()))//2
    bits=M+1
    mask=(1<<bits)-1
    pos={v:i for i,v in enumerate(order)}
    cur={0:1}
    for i,v in enumerate(order):
        edges=[pos[w] for w in g[v] if pos[w]>i and not(skip and O in (v,w))]
        choices=[[],[]]
        for sub in range(1<<len(edges)):
            rem=sum(1<<j for k,j in enumerate(edges) if sub>>k&1)
            n=sub.bit_count()
            choices[n%2].append((rem,bits*n))
        nxt={}
        for state,poly in cur.items():
            parity=state>>i&1
            base=state^(parity<<i)
            for m,k in choices[parity]:
                j=m^base
                nxt[j]=nxt.get(j,0)+(poly<<k)
        cur=nxt
    assert list(cur)==[0]
    a=[cur[0]>>(j*bits)&mask for j in range(M+1)]
    assert not any(a[1::2])
    return a

N=22
def mul(*args):
    out=[1]+[0]*N
    for term in args:
        r=[0]*(N+1)
        for i,x in enumerate(out):
            if x:
                for j,y in enumerate(term[:N+1-i]):
                    if y:
                        r[i+j]+=x*y
        out=r
    return out

def inv(a):
    assert a[0]==1
    b=[1]
    for k in range(1,N+1):
        b.append(-sum(a[j]*b[k-j] for j in range(1,min(k+1,len(a)))))
    return b

def solve(after,before):
    c=mul(after,inv(before))
    f=mul(c,c,inv([1,0,-2,0,1]))
    W=mul([0,1],inv(f))
    A=mul(*([W]*8))
    # h>=order 8, so only the terms 0 and 2 in F matter through order 22.
    assert f[:4]==[1,0,2,0]
    h=mul(A,[1]+[0]*N)
    assert not any(h[:8])
    assert mul(h,inv([1]+[2*q for q in mul(h,h)[1:]]))==A
    return c,h

def numeric(c1,c0,t):
    def ev(poly,z):
        return sum(u*z**i for i,u in enumerate(poly))
    # C is fitted by no external data. We evaluate the entire finite polynomials.
    def C(z):return ev(c1,z)/ev(c0,z)
    def F(z):return (C(z)/(1-z*z))**2
    A=(t/F(t))**8
    z=A
    for _ in range(5):
        z=A*F(z)
    return [str(C(t)),str(A),str(z)]

def main():
    from decimal import Decimal,getcontext
    getcontext().prec=48
    rows=[]
    for R in range(2,6):
        g=graph(R)
        order=find_order(g)
        c1=even(g,order)
        c0=even(g,order,True)
        assert sum(c1)==2**(len(c1)-len(g))
        assert sum(c0)*4==sum(c1)
        c,h=solve(c1,c0)
        record=dict(radius=R,vertices_after_leaf_pruning=len(g),edges=len(c1)-1,
                    width=width(g,order),even_after=c1,even_before=c0,
                    C_even_from_0=c[::2],h_even_from_8=h[8::2],last_rigorous_degree=8+2*R,
                    C_A_z5_at_t_0_218=numeric(c1,c0,Decimal('0.218')))
        if rows:
            assert rows[-1]['h_even_from_8'][:R]==h[8::2][:R]
        rows.append(record)
        print(R,h[8::2],record['C_A_z5_at_t_0_218'][-1],flush=True)
    out=dict(note='Full even-subgraph counts from lattice, no pressure input. Decimal evaluations are illustrative.',rows=rows)
    (root/'Corner180.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
if __name__=='__main__':
    main()
