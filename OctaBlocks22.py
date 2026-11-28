"""Exact half-octahedron partition sums and Walsh energies at tanh(K/2)=1/9."""
from itertools import product
from math import log

def audit(R):
    coords=sorted([(x,y,z) for x in range(-R,R+1) for y in range(-R,R+1)
                   for z in range(R+1) if abs(x)+abs(y)+z<=R],key=lambda p:(p[2],p[1],p[0]))
    n=sum(z==0 for x,y,z in coords)
    edges=[[],[]]
    for i,p in enumerate(coords):
        for j,q in enumerate(coords[:i]):
            if sum(abs(a-b) for a,b in zip(p,q))==1:
                edges[int(p[2]>0 or q[2]>0)].append((i,j))
    weights=[[a**(len(es)-k)*b**k for k in range(len(es)+1)]
             for (a,b),es in zip([(5,4),(25,16)],edges)]
    def cut(m,es):
        return sum(((m>>i)^(m>>j))&1 for i,j in es)
    w=[0]*(1<<n)
    horizon=[cut(m,edges[0]) for m in range(1<<n)]
    for m in range(1<<len(coords)):
        s=m%(1<<n)
        w[s]+=weights[0][horizon[s]]*weights[1][cut(m,edges[1])]
    for j in range(n):
        bit=1<<j
        for i in range(len(w)):
            if not i&bit:
                a,b=w[i],w[i+bit]
                w[i],w[i+bit]=a+b,a-b
    full=sum(a*a for a in w)
    volume=(4*R**3+6*R**2+8*R+3)//3
    rows=[[i for i,p in enumerate(coords[:n]) if p[1]==y] for y in range(-R,R+1)]
    pairs=[row[i:i+2] for row in rows for i in range(0,len(row),2)]
    for name,blocks in [('pairs',pairs),('rows',rows)]:
        masks=[sum(1<<i for i in b) for b in blocks]
        keep=sum(a*a for S,a in enumerate(w) if all((S&b).bit_count()%2==0 for b in masks))
        k=len(blocks)-1
        assert full*81**k>=keep*82**k and full<=keep*2**k
        print(R,name,len(blocks),log(full/keep)/volume)
if __name__=='__main__':
    for radius in (1,2):
        audit(radius)
