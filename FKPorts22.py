"""FK connectivity through six shared cubic-lattice ports, independent checks."""
from fractions import Fraction as F

from math import log,sqrt,tanh

def tree(m,teeth):
    edges=[(m+j,m+j+1) for j in range(m-1)]+[(j,m+j) for j in range(m) if teeth>>j&1]
    return edges

def fk(m,teeth,t):
    edges=tree(m,teeth)
    n=len(edges)
    out=[F(0) for _ in range(1<<m)]
    for used in range(1<<n):
        label=list(range(2*m))
        for k,(i,j) in enumerate(edges):
            if used>>k&1:
                a,b=label[i],label[j]
                label=[a if c==b else c for c in label]
        blocks={}
        for j in range(m):blocks[label[j]]=blocks.get(label[j],0)|(1<<j)
        p=t**used.bit_count()*(1-t)**(n-used.bit_count())
        for s in range(1<<m):
            if all(not((s&block).bit_count()%2) for block in blocks.values()):out[s]+=p
    return out

def length(s,m):
    pos=[j for j in range(m) if s>>j&1]
    return len(pos)+sum(b-a for a,b in zip(pos[::2],pos[1::2]))

def check():
    t=F(9,41)
    m=6
    # Actual FK enumeration on a tree where each open edge has probability t.
    out=fk(m,63,t)
    expected=[t**length(s,m) if s.bit_count()%2==0 else 0 for s in range(1<<m)]
    assert out==expected
    Fm=sum(x*x for x in out)
    a=t*t
    u=v=F(1)
    for _ in range(2,m+1):u,v=v,(1+a)*v-(a-a**3)*u
    assert Fm==v
    diag=[s for s in range(1<<m) if not s.bit_count()%2]
    # A single positive diagonal in each row below the inclusion ordering.
    assert all(t**length(u,m)>0 for u in diag)
    k=.221654626
    a=tanh(k)**2
    lam=(1+a+sqrt((1-a)**2+4*a**3))/2
    print('six-port F6 rational',Fm,'rate log lambda per port',log(lam))

if __name__=='__main__':check()
def connected_rank(m,p=1009):
    masks=[i for i in range(1<<m) if i.bit_count()%2==0]
    t=9*pow(41,-1,p)%p
    a=[[pow(t,length(s,m)+2*(s & ~u).bit_count(),p) for s in masks] for u in masks]
    pivots=0
    for j in range(len(masks)):
        r=next((i for i in range(pivots,len(a)) if a[i][j]),None)
        if r is None:continue
        a[pivots],a[r]=a[r],a[pivots]
        row=a[pivots]
        inv=pow(row[j],-1,p)
        for i in range(pivots+1,len(a)):
            k=a[i][j]*inv%p
            a[i]=[(x-k*y)%p for x,y in zip(a[i],row)]
        pivots+=1
    return pivots
if __name__=='__main__':
    assert connected_rank(6)==32

