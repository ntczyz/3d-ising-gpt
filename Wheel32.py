"""Physical 3x3x2 conditional arm tables and polynomial rank obstruction."""
from sympy import Poly, symbols, factor
from itertools import combinations
from Hidden31 import EDGES, A, N, layer
def count(b):
    return sum((b&e).bit_count()==1 for e in EDGES)
def physical():
    w=[[0]*34 for _ in range(512)]
    cuts=list(map(count,range(512)))
    for s in range(512):
        for r in range(512):
            w[s&A][cuts[s]+cuts[r]+(s^r).bit_count()]+=1
    return w

def show():
    q,t=symbols('q t')
    bins=physical()
    get=lambda mask:sum(n*q**i for i,n in enumerate(bins[mask]))
    d=Poly(2*q*get(2)-(1+q**2)*get(34),q)
    print('Delta:',factor(d.as_expr()))
    tr=Poly(sum(a*(1-t)**i[0]*(1+t)**(35-i[0]) for i,a in d.terms()),t)
    print('t Bern:',factor(tr.as_expr()))
    w=[[int(k==0 and m==0) for m in range(N)] for k in range(13)]
    for n in range(2):
        w=layer(w)
        for mask in (34,130,170):
            ans=[]
            for k in range(13):
                ans.append(w[k][mask]-sum(w[i][0]*ans[k-i] for i in range(1,k+1)))
            print(n+1,mask,ans)
if __name__=='__main__':
    show()
