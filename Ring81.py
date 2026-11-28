"""Source sectors on consecutive (111) triangular planes; all checks use integer weights."""
from collections import Counter
from itertools import combinations
from fractions import Fraction as F
from Cap80 import level,masks


def high_rows(h):
    return masks(level(h),level(h+1))


def split(rows,A,B):
    """Symbolic high-temperature coefficient histogram in a single physical interface."""
    terms=Counter({(0,0):1})
    for i,parents in enumerate(rows):
        opts=[s for s in range(parents+1) if s&~parents==0 and s.bit_count()%2==(B>>i&1)]
        nxt=Counter()
        for s in opts:
            for (a,k),n in terms.items(): nxt[a^s,k+s.bit_count()]+=n
        terms=nxt
    return {k:n for (a,k),n in terms.items() if a==A}


def ring_formula(n,b,s):
    # Take the first endpoint at every marked side. Flipping an edge toggles both ends.
    r=s^b
    if r.bit_count()%2: return []
    y=0
    bit=0
    for i in range(n):
        bit^=r>>i&1
        y|=bit<<i
    k=(y&~b).bit_count()
    return sorted([b.bit_count()+2*k,b.bit_count()+2*(n-b.bit_count()-k)])


def coefficient_matrix(h,t):
    rows=high_rows(h)
    n=len(level(h))
    # Enumerate from low spins, integer multiples of the same column-independent denominator.
    a,b=t.numerator,t.denominator
    table=[]
    for B in range(0,1<<len(rows)):
        if B.bit_count()%2: continue
        vals=[]
        for s in range(1<<n):
            val=1
            for i,m in enumerate(rows):
                k=(s&m).bit_count(); d=m.bit_count()
                p=(b+a)**(d-k)*(b-a)**k
                q=(b-a)**(d-k)*(b+a)**k
                val*= (p-q if B>>i&1 else p+q)//2
            vals.append(val)
        for j in range(n):
            for l in range(1<<n):
                if not l>>j&1:
                    u,v=vals[l],vals[l^(1<<j)]
                    vals[l],vals[l^(1<<j)]=u+v,u-v
        table.append((B,vals))
    return table


def free_tail(t):
    a,b=t.numerator,t.denominator
    v=[]
    for s in range(1024):
        z=1
        for p in high_rows(3):
            k=(p&s).bit_count(); d=p.bit_count()
            z*=((b+a)**(d-k)*(b-a)**k+(b-a)**(d-k)*(b+a)**k)//2
        v.append(z)
    for j in range(10):
        for i in range(1024):
            if not i>>j&1:
                x,y=v[i],v[i^(1<<j)]
                v[i],v[i^(1<<j)]=x+y,x-y
    return v


def test_minor(h,p=1013,t=17):
    P=high_rows(h)
    lo,hi=level(h),level(h+1)
    children=[hi.index((x+1,y,z)) for x,y,z in lo]
    n=len(lo)
    a=[]
    for s in range(1<<n):
        row=[]
        for y in range(1<<n):
            large=sum(((y>>j)&1)<<v for j,v in enumerate(children))
            z=1
            for j,m in enumerate(P):
                k=(s&m).bit_count()
                if large>>j&1:k=m.bit_count()-k
                z=z*pow(1-t,k,p)*pow(1+t,m.bit_count()-k,p)%p
            row.append(z)
        a.append(row)
    det=1
    for k in range(len(a)):
        j=next(j for j in range(k,len(a)) if a[j][k])
        if j!=k:a[k],a[j]=a[j],a[k];det=-det
        z=a[k][k];det=det*z%p
        for j in range(k+1,len(a)):
            ratio=a[j][k]*pow(z,-1,p)%p
            a[j]=[(x-ratio*y)%p for x,y in zip(a[j],a[k])]
    assert det==pow(4*t*(1-t*t)**2,n*(1<<(n-1)),p)


if __name__=="__main__":
    for n in range(3,8):
        for b in range(1<<n):
            direct={}
            for y in range(1<<n):
                rot=((y<<1)&((1<<n)-1))|(y>>(n-1))
                direct.setdefault(b^rot^y,[]).append(b.bit_count()+2*(y&~b).bit_count())
            assert all(sorted(direct.get(s,[]))==ring_formula(n,b,s) for s in range(1<<n))
    t=F(5,23)
    rows=high_rows(2)
    side=sum(1<<j for j,m in enumerate(rows) if m.bit_count()==2)
    even=[i for i in range(64) if not i.bit_count()%2]
    table=coefficient_matrix(2,t)
    flagged=[B for B,v in table if (side&B).bit_count()>=5]
    constant=[B for B,v in table if all(v[i]==v[0] for i in even)]
    assert set(flagged)==set(constant) and len(constant)==56
    print("constant columns",len(constant),"of",len(table))
    assert split(rows,0,1023)==split(rows,3,1023)=={10:6,12:2}
    # Ten sources on level three and no sources on level four. Lowest term equals the
    # number of choices of one outgoing edge per source, with even degree at every tip.
    tail=high_rows(3)
    counts=Counter({0:1})
    for mask in tail:
        new=counts.copy()
        for i,j in combinations([k for k in range(10) if mask>>k&1],2):
            pair=(1<<i)|(1<<j)
            for s,n in counts.items():
                if s&pair==0: new[s|pair]+=n
        counts=new
    print("ten-source leading coefficient",counts[1023])
    # For the 56 regenerated columns, each constrained perimeter spin is equal.
    # At leading order every boundary degree-two odd site gives 2t, every odd
    # interior triple gives 3t, and the spin sum of the two aligned states gives 1/32.
    lead=sum((2**(side&B).bit_count())*prod_odd*counts[B]//32
             for B in flagged if B.bit_count()==6
             for prod_odd in [3 if any(B>>i&1 and m.bit_count()==3
                                       for i,m in enumerate(rows)) else 1])
    print("rank-one denominator mass leading [t^12]",lead)
    terminal=free_tail(t)
    first=dict(coefficient_matrix(1,t))
    h=[sum(v[i]*terminal[B] for B,v in table) for i in range(64)]
    eta=((3*t+t**3)/(1+3*t*t))**2
    D=sum(first[A][0]*h[A] for A in even)
    N=sum(first[A][3]*h[A] for A in even)
    from Cap80 import cap
    assert F(N,D)==cap(4,(1-t)/(1+t))
    for mark in (flagged,[1023]):
        z=sum(v[0]*terminal[B] for B,v in table if B in mark)*sum(first[A][0] for A in even)
        trunc=F(N-eta*z,D-z)
        assert F(N,D)-trunc==F(z,D-z)*(eta-F(N,D))>0
        print(len(mark),"absolute correlation loss",float(F(N,D)-trunc))
    for h in range(3):test_minor(h)
