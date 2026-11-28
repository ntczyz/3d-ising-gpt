"""Fixed top ports OXYE. Finite-width depth transfer for 3 by w slab footprints."""
import numpy as np
from fractions import Fraction as F
from Trial17Perron import endpoints

PORTS=(0,3,9,6,12,5,10,15) # vacuum, OX, OY, XE, YE, OE, XY, Q
def bonds(w):
    return [(i,i+1) for i in range(3*w) if i%3<2]+[(i,i+3) for i in range(3*(w-1))]

def coefficients(w,hmax,order):
    m=1<<(3*w)
    ids=np.arange(m)
    shifts=np.array([s.bit_count() for s in ids])
    def edge(a,i,j):
        b=a.copy()
        b[:,1:]+=a[ids^((1<<i)|(1<<j)),:-1]
        return b
    def vert(a):
        b=a*0
        for k in range(3*w+1):
            sel=shifts==k
            b[sel,k:]=a[sel,:order+1-k]
        return b
    a=np.zeros((m,order+1),dtype=object)
    a[0,0]=1
    out=[]
    for _ in range(hmax):
        a=vert(a)
        for i,j in bonds(w):a=edge(a,i,j)
        z,ox,oy,xe,ye,oe,xy,q=edge(edge(vert(a),0,1),0,3)[list(PORTS)]
        prod=lambda u,v:np.convolve(u,v)[:order+1]
        num=prod(z,q)-prod(ox,ye)-prod(oy,xe)+prod(oe,xy)
        den=prod(z,z+np.r_[0,xe[:-1]])
        e=np.zeros(order+1,dtype=object)
        for k in range(1,order+1):
            e[k]=num[k-1]-sum(den[j]*e[k-j] for j in range(1,k+1))
        out.append(e)
    return out

def bound(w,h):
    states=[s for s in range(1<<(3*w)) if s.bit_count()%2==0]
    index={s:i for i,s in enumerate(states)}
    unit=1<<200
    perms={}
    for i,j in bonds(w):
        perms[i,j]=[index[s^(1<<i)^(1<<j)] for s in states]
    ends=list(endpoints())
    results=[]
    for t,upper in zip(ends,(False,True)):
        def scale(a,q):
            return (a*q.numerator+(q.denominator-1 if upper else 0))//q.denominator
        def edge(a,i,j):return a+scale(a[:,perms[i,j]],t)
        def vert(a):
            b=a.copy()
            for k in range(2,3*w+1,2):
                inds=[i for i,s in enumerate(states) if s.bit_count()==k]
                b[:,inds]=scale(b[:,inds],t**k)
            return b
        a=np.zeros((8,len(states)),dtype=object)
        for i,s in enumerate(PORTS):a[i,index[s]]=unit
        a=vert(edge(edge(a,0,3),0,1))
        for _ in range(h):
            for i,j in reversed(bonds(w)):a=edge(a,i,j)
            a=vert(a)
        results.append(a)
    L,H=results
    def interval(k):
        return min(F(int(n),int(d)) for n,d in zip(L[k],H[0])),max(
            F(int(n),int(d)) for n,d in zip(H[k],L[0]))
    ox,oy,xe,ye,oe,xy,q=(interval(i) for i in range(1,8))
    low=q[0]-ox[1]*ye[1]-oy[1]*xe[1]+oe[0]*xy[0]
    high=q[1]-ox[0]*ye[0]-oy[0]*xe[0]+oe[1]*xy[1]
    assert low>0
    return ends[0]*low/(1+ends[1]*xe[1]),ends[1]*high/(1+ends[0]*xe[0])

if __name__=='__main__':
    a,b=(coefficients(w,12,27) for w in (2,3))
    for i,(x,y) in enumerate(zip(a,b),1):
        print(i,[(j,c) for j,c in enumerate(y-x) if c][:5],flush=True)
    q=[bound(w,24) for w in (2,3)]
    for w,(a,b) in zip((2,3),q):print(w,float(a),float(b),float(b-a))
    (a,b),(c,d)=q
    print('gain',float(c-b),float(d-a))
def row_tails(h,rmax,order):
    """Sweep y from the added side towards the observed ports, at fixed depth h."""
    ids=np.arange(1<<(3*h))
    pc=np.array([s.bit_count() for s in ids])
    def edge(a,i,j):
        b=a.copy();b[:,1:]+=a[ids^((1<<i)|(1<<j)),:-1]
        return b
    def vertical(a,source=0):
        b=a*0
        for k in range(3*h+1):
            s=pc==k
            b[s,k:]=a[ids[s]^source,:order+1-k]
        return b
    def row(a):
        for i,j in bonds(h):a=edge(a,i,j)
        return a
    def response(a):
        # Output on physical y=0 while summing y=1; optional Y' source at
        # site x=0 of that row toggles the old parity on the last interface.
        smooth=[row(vertical(a,source)) for source in (0,1)]
        base={}
        for s in PORTS:
            # Bits 0,1,2 denote O,X,E; bit 3 denotes Y.
            base[s]=smooth[s>>3][s&7]
        f=[]
        for s in PORTS:
            q=np.zeros(order+1,dtype=object)
            for e,b in ((0,0),(3,1),(9,1),(10,2)):
                j=s^e
                k=b+j.bit_count()
                q[k:]+=base[j][:order+1-k]
            f.append(q)
        z,ox,oy,xe,ye,oe,xy,q=f
        prod=lambda u,v:np.convolve(u,v)[:order+1]
        num=prod(z,q)-prod(ox,ye)-prod(oy,xe)+prod(oe,xy)
        den=prod(z,z+np.r_[0,xe[:-1]])
        out=np.zeros(order+1,dtype=object)
        for k in range(1,order+1):
            out[k]=num[k-1]-sum(den[j]*out[k-j] for j in range(1,k+1))
        return out
    a=np.zeros((len(ids),order+1),dtype=object)
    a[0,0]=1
    ans=[]
    for r in range(2,rmax+1):
        a=row(vertical(a))
        ans.append(response(a))
    return ans

if __name__=='__main__':
    for h in (2,3):
        e=row_tails(h,13,37)
        for r in range(3,14):
            diff=e[r-2]-e[r-3]
            print('row',h,r,[(k,c) for k,c in enumerate(diff) if c][:2])
if __name__=='__main__':
    a,b=bound(2,24)
    c,d=bound(3,24)
    e,f=bound(4,24)
    assert c>F(1337874910594980,10**22) and d<F(1337874910594987,10**22)
    assert c-b>F(133566379613351,10**22) and d-a<F(133566379613359,10**22)
    assert d-c<F(525,10**24)
    assert e>d and f-e<F(319,10**22)
    print('3x4',float(e),float(f),'increment',float(e-d),float(f-c))
