"""Level three, exact through loops. One half-cone, t = p/q.
The other half is a mirror copy. Integers are maintained in the matrix
product, and an independent signed return coefficient is computed without it."""
from ConeCheck148 import Q, adj, prod, spin, signed_step
from collections import defaultdict
from pathlib import Path
import json


def cone(level=3):
    layer, graph = [], []
    for k in range(1,level+1):
        layer += [(i,y) for i in range(1,k+1)
                   for y in range(-k,k+1) if i+abs(y)==k]
        graph += [(i,y,k) for i,y in layer]
    return layer,graph


def signed_return(t,layer,black):
    old={(0,0):Q(1)}
    for n,prev in ((1,0),(4,1)):
        mask=(1<<n)-1
        old=signed_step(old,t,n,black&mask,(1<<prev)-1,adj(layer[:n]))
    a,b=(1+t*t)/(2*t),(1-t*t)/(2*t)
    c,d=(1+t*t)/(1-t*t),2*t/(1-t*t)
    # End mask of flips is prescribed. Every bipartite edge is eligible.
    row={0:Q(1)}
    for e in adj(layer):
        assert spin(e,black)<0
        nxt=defaultdict(Q)
        for s,value in row.items():
            nxt[s]+=value*c
            nxt[s^e]-=value*d
        row=nxt
    total=Q(0)
    last=(1<<len(layer))-1
    new=last^15
    for (s,f),value in old.items():
        initial=s|new
        flip=f|(new&black)
        g=flip^black
        if g & ~initial: continue
        total+=value*a**(initial^g).bit_count()*b**g.bit_count()*row.get(initial^last,0)
    return total


def run(t):
    p,q=t.numerator,t.denominator
    layer,H=cone()
    black=sum(1<<j for j,(i,y) in enumerate(layer) if (i+y)%2==0)
    A=[[1]]
    den=1
    horizontal=0
    for n in [1,4,9]:
        prev=len(A)
        bonds=adj(layer[:n])
        horizontal+=len(bonds)
        unit=1<<n
        den*=(2*q)**n*q**len(bonds)
        old_n=prev.bit_length()-1
        vert=[(q+p)**(old_n-k)*(q-p)**k for k in range(old_n+1)]
        extra=[(q+p)**(n-old_n-k)*(q-p)**k for k in range(n-old_n+1)]
        horiz=[prod(q+p*spin(e,z) for e in bonds) for z in range(unit)]
        # A is padded by identity above the previously active bits.
        out=[]
        for i in range(unit):
            start=i//prev*prev
            a=A[i%prev]
            # An XOR by the previous spin only alters low bits.
            low=[sum(aa*vert[(s^z).bit_count()] for s,aa in enumerate(a))
                 for z in range(prev)]
            out.append([horiz[j]*low[j%prev]*extra[((j^start)//prev).bit_count()]
                        for j in range(unit)])
        A=out
    n=len(layer)
    v=len(H)
    es=adj(H)
    assert (n,v,len(es),horizontal)==(9,14,18,13)
    z=Q(sum(prod(q+p*spin(e,s) for e in es) for s in range(1<<v)),q**len(es))
    mass=Q(sum(map(sum,A)),den)
    assert z==mass*(1<<(v-n))
    scale=(1-t*t)**(-horizontal)
    frob=Q(sum(x*x for row in A for x in row),den**2)
    ret=signed_return(t,layer,black)
    assert ret==scale*t**(-v)*frob/(1<<n)
    lower=scale*t**(-v)*mass**2/(1<<(3*n))
    assert 0<lower<=ret
    return dict(t=t,sites=v,edges=len(es),cycle_rank=len(es)-v+1,
                free_Z_over_cosh=z,coefficient=ret,eq7_lower=lower,ratio=ret/lower)


if __name__=='__main__':
    rows=[run(t) for t in [Q(1,4),Q(1,2),Q(2,3)]]
    for r in rows:
        print(r['t'],r['free_Z_over_cosh'],float(r['ratio']))
    Path(__file__).with_suffix(".json").write_text(json.dumps(rows,default=str,indent=2)+"\n")
