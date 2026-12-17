"""All bonds use t=tanh(K). No floating point, no sampled configurations.
1. An induced cubic embedding with variable paths, then hidden-spin summation.
2. A different five-level ladder check by raw spin summation.
"""
from itertools import combinations, product
from collections import Counter
from math import comb

def walk(s,p):
    a=s[-1]
    assert sum(x!=y for x,y in zip(a,p))==1
    j=next(i for i,(x,y) in enumerate(zip(a,p)) if x!=y)
    k=1 if p[j]>a[j] else -1
    for v in range(a[j]+k,p[j]+k,k):
        s.append(a[:j]+(v,)+a[j+1:])

def post(i,d):
    x=64*i
    s=[(x,0,0)]
    if d<2:
        walk(s,(x+16*(1-2*d),0,0))
    else:
        a=1-2*(d-2)
        walk(s,(x,16*a,0))
        walk(s,(x+8*a,16*a,0))
    return s

def cubic(edges):
    # Each ray goes up in a distinct x column. Each edge uses a new z level.
    pos=Counter()
    occupied=set()
    total=0
    arms=[]
    for e,(i,j,length) in enumerate(edges):
        assert i!=j and pos[i]<4 and pos[j]<4
        a,b=post(i,pos[i]),post(j,pos[j])
        pos[i]+=1
        pos[j]+=1
        z=8*(e+1)
        x,y,_=a[-1]
        X,Y,_=b[-1]
        base=len(a)+len(b)-2+2*z+abs(x-X)-y-Y
        assert (length-base)%2==0
        far=(length-base)//2
        assert far>=32
        walk(a,(x,y,z))
        walk(a,(x,far,z))
        walk(a,(X,far,z))
        walk(a,(X,Y,z))
        walk(b,(X,Y,z))
        a.extend(reversed(b[:-1]))
        assert len(a)==length+1 and len(set(a))==len(a)
        assert not occupied.intersection(a[1:-1])
        occupied.update(a)
        total+=length
        arms.append(a)
    assert len(occupied)==total-len(edges)+len(pos)
    # Even unintended nearest neighbours between any two wires are excluded.
    ng=sum(q in occupied for x,y,z in occupied
           for q in [(x+1,y,z),(x,y+1,z),(x,y,z+1)])
    assert ng==total
    return arms

def layout():
    # 0..3 are ports, 4 the centre. Each pair has two private splitters.
    Delta=1024
    g=[]
    for k,(i,j) in enumerate(combinations(range(4),2)):
        a=5+2*k
        b=a+1
        g.extend([(i,a,2*Delta),(j,b,2*Delta)]+[(a,b,4*Delta)]*3)
    g.extend((i,4,5*Delta) for i in range(4))
    w=cubic(g)
    print('cubic induced layout:',len(g),'paths',sum(len(p)-1 for p in w),'bonds',
          'unit',Delta,'pair order',8*Delta,'four-point order',20*Delta)
    return g,w

def unpack(n,maxdeg,b=144):
    """Balanced base, sufficient for the signed intermediate spin weights."""
    a=[]
    mask=(1<<b)-1
    h=1<<(b-1)
    for _ in range(maxdeg+1):
        c=((n+h)&mask)-h
        a.append(c)
        n=(n-c)>>b
    return a

def four():
    # q = t^Delta. All degree-2 wires contracted. At most 22 remaining
    # binary choices after contracting the splitters with their two leads
    # (even/odd selections in each bundle of three, and four spokes).
    # The spin signs are averaged in Z, before reducing modulo 4.
    B=144
    q=1<<B
    m=(1<<(B*21+4))-1
    pairs=list(combinations(range(4),2))
    signs=list(product([-1,1],repeat=4))
    lines=[]
    for s in signs:
        angles=[s[i]*s[j] for i,j in pairs]
        star=1
        for a in s[1:]:
            star*=1+a*q**5
        lines.append((angles,s[0]*s[1]*s[2]*s[3],
                     [tuple(1+comb(k,2)*q**8+a*(k*q**8+comb(k,3)*q**16)
                        for k in range(4)) for a in angles],
                     [star,star*(1+s[0]*q**5)]))
    seen=set()
    for counts in product(range(4),repeat=6):
        v=[]
        for angles,par,row,star in lines:
            w=1
            for f,c in zip(row,counts):
                w=(w*f[c])&m
            v.append((angles,par,star,w))
        for bit in (0,1):
            h=[0]*8
            for angles,par,star,w in v:
                z=(w*star[bit])&m
                h[0]+=z
                h[1]+=par*z
                for i,a in enumerate(angles):
                    h[i+2]+=a*z
            assert all(z%16==0 for z in h)
            # Integer first. Four extra bits keep the full top lane after /16.
            Z,A,*P=[unpack(z//16,20,B) for z in h]
            assert Z[0]==1 and all(c==0 for c in Z[1:8])
            assert not any(A[:16]) and all(not any(p[:8]) for p in P)
            # Z differs from 1 at order >=8. Products start at >=16.
            # Thus denominators cannot affect [q^20] of the fourth cumulant.
            conn=A[20]-sum(P[i][a]*P[5-i][20-a] for i in range(3) for a in range(8,13))
            key=tuple(p[8]%4 for p in P)+(conn%4,)
            assert key==counts+((-2*bit)%4,) and conn==-2*bit
            seen.add(key)
    assert len(seen)==8192
    print('distinct normalized rows mod 4:',len(seen),'of',2**13)

def ladder(n):
    # Two rails, both endpoints at level 0. Optional rungs are literal edges.
    base=1<<96
    tab={}
    for r in range(1<<n):
        z=f=0
        edges=[(j,j+2) for j in range(2*n-2)]+[(2*j,2*j+1) for j in range(n) if (r>>j)&1]
        for s in product([-1,1],repeat=2*n):
            w=1
            for a,b in edges:
                w*=1+base*s[a]*s[b]
            z+=w
            f+=w*s[0]*s[1]
        assert z%(1<<(2*n))==f%(1<<(2*n))==0
        tab[r]=z>>(2*n),(f>>(2*n))*base**2
    found=set()
    for v in product(range(4),repeat=n):
        # Three independent ladders. Each connection adds one step at each end.
        p,q=1,0
        for i in (1,2,3):
            a,b=tab[sum(1<<j for j,c in enumerate(v) if c>=i)]
            p,q=p*a+q*b,q*a+p*b
        den=unpack(p,2*n+1,96)
        num=unpack(q,2*n+1,96)
        assert den[0]==1
        series=[]
        for j,g in enumerate(num):
            series.append((g-sum(den[k]*series[j-k] for k in range(1,j+1)))%4)
        found.add(tuple(series[3::2]))
    assert len(found)==4**n
    print(n,'rung levels:',len(found),'distinct correlated jets mod 4, direct spin sums')

if __name__=='__main__':
    layout()
    four()
    ladder(5)
