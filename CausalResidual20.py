"""Taylor coefficients as integers, layer transfer for the 3x2 lexicographic past."""
import numpy as np

EDGES=[(0,1),(1,2),(3,4),(4,5),(0,3),(1,4),(2,5)]
def add(a,i,j):
    flip= (1<<i) | (1<<j)
    out=a.copy()
    out[:,1:]+=a[np.arange(64)^flip,:-1]
    return out

def vertical(a):
    out=a.copy()*0
    for i,row in enumerate(a):
        shift=i.bit_count()
        if shift:out[i,shift:]=row[:-shift]
        else:out[i]=row
    return out

def layer(a):
    a=vertical(a)
    for i,j in EDGES:a=add(a,i,j)
    return a

def correction(a):
    f=add(add(vertical(a),0,1),0,3)
    z,ox,oy,xe,ye,oe,xy,q=f[[0,3,9,6,12,5,10,15]]
    m=len(z)
    prod=lambda p,q: np.convolve(p,q)[:m]
    num=prod(z,q)-prod(ox,ye)-prod(oy,xe)+prod(oe,xy)
    den=prod(z,z+np.r_[0,xe[:-1]])
    assert den[0]==1
    coef=np.zeros(m,dtype=object)
    for k in range(1,m):
        coef[k]=num[k-1]-sum(den[j]*coef[k-j] for j in range(1,k+1))
    return coef

def run(m=42):
    a=np.zeros((64,m+1),dtype=object)
    a[0,0]=1
    prev=np.zeros(m+1,dtype=object)
    for depth in range(1,12):
        a=layer(a)
        e=correction(a)
        diff=[(i,c) for i,c in enumerate(e-prev) if c]
        print(depth,'E',list(e[11:20:2]),'difference',diff[:3])
        prev=e
if __name__=='__main__':run()
def infinite_depth_interval(depth=16,vacuum=False):
    from fractions import Fraction as F
    from Trial17Perron import endpoints
    lo,hi=endpoints()
    unit=1<<160
    cols=[s for s in range(64) if s.bit_count()%2==0]
    if vacuum:cols=[0]
    tables=[]
    for t,upper in [(lo,False),(hi,True)]:
        def scale(v,f):
            return (v*f.numerator+(f.denominator-1 if upper else 0))//f.denominator
        def step(a,i,j):
            return a+scale(a[np.arange(64)^((1<<i)|(1<<j))],t)
        def move(a):
            return np.array([scale(row,t**s.bit_count()) for s,row in enumerate(a)])
        v=np.eye(64,dtype=object)[:,cols]*unit
        for _ in range(depth):
            v=move(v)
            for i,j in EDGES:v=step(v,i,j)
        tables.append(step(step(move(v),0,1),0,3))
    L,H=tables
    def interval(s):
        return (min(F(int(n),int(d)) for n,d in zip(L[s],H[0])),
                max(F(int(n),int(d)) for n,d in zip(H[s],L[0])))
    ox,oy,xe,ye,oe,xy,q=(interval(i) for i in (3,9,6,12,5,10,15))
    low=q[0]-ox[1]*ye[1]-oy[1]*xe[1]+oe[0]*xy[0]
    high=q[1]-ox[0]*ye[0]-oy[0]*xe[0]+oe[1]*xy[1]
    assert low>0
    a,b=lo*low/(1+hi*xe[1]),hi*high/(1+lo*xe[0])
    print('h =' if vacuum else 'all h >=',depth, float(a),float(b),'width',float(b-a))
    return a,b

if __name__=='__main__':
    for depth in (8,12,16,24):
        a,b=infinite_depth_interval(depth)
        if depth==24:
            from fractions import Fraction
            assert b-a < Fraction(1055,10**27)
            assert a > Fraction(12043085309816282,10**23)
            assert b < Fraction(12043085309816285,10**23)
    a,b=infinite_depth_interval(2,True)
    c,d=infinite_depth_interval(3,True)
    assert c>b
    print("third-layer increment at same K",float(c-b),float(d-a))

