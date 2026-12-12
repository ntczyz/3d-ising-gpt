"""Integer checks of the planar and stacked sector sums and the row transfer."""
from fractions import Fraction
from itertools import product
from math import prod
from pathlib import Path
import json
from Phase167 import Torus, low


def shift(word,n,p,axis):
    return sum(((word >> (((i+(axis==0))%n)*p+(j+(axis==1))%p)) & 1) << (i*p+j)
               for i,j in product(range(n),range(p)))


def diff(word,n,p):
    y = word ^ shift(word,n,p,0)
    return y ^ shift(y,n,p,1)


def rowcol(n,p,word):
    rows = [sum((word>>(i*p+j))&1 for j in range(p))%2 for i in range(n)]
    cols = [sum((word>>(i*p+j))&1 for i in range(n))%2 for j in range(p)]
    return tuple(rows+cols)


def plane(n,p):
    images, reps = {}, {}
    for w in range(1<<(n*p)):
        z=diff(w,n,p)
        assert not any(rowcol(n,p,z))
        images.setdefault(z,w)
        if w.bit_count()%2==0:
            reps.setdefault(rowcol(n,p,w),w)
    assert len(images)==1<<((n-1)*(p-1))
    assert len(reps)==1<<(n+p-2)
    return images, list(reps.values())


def rank(rows):
    done={}
    for w in rows:
        while w:
            i=w.bit_length()-1
            if i in done:
                w ^= done[i]
            else:
                done[i]=w
                break
    return len(done)


def powers(r,s):
    a=Fraction(4*r*s*(s*s+r*r),s**4+6*s*s*r*r+r**4)
    return a.numerator,a.denominator


def integer_weight(V,x,y):
    field=[(y-x)**i*(y+x)**(V-i) for i in range(V+1)]
    flip=[(y*y-x*x)**i*y**(2*(V-i)) for i in range(V+1)]
    return field,flip


def check(m,n,p,q,r=1,s=3):
    assert 0<q<=m
    cyc=q==m
    x,y=powers(r,s)
    A=n*p
    V=A*q
    scale=y**(3*V)
    T=Torus((m,n,p))
    images,reps=plane(n,p)
    if not cyc:
        reps=[0]
    # Verify dimension of the intersection of im(FE) with each restricted coordinate subspace.
    dim=q*(n-1)*(p-1)+int(cyc)*(n+p-2)
    offsets=(T.size,0)
    def tag(offset,w):
        return sum(1<<(4*(offset+i)) for i in low(w))
    for offset in offsets:
        assert V-rank(T.residual(tag(offset,1<<i))[0] for i in range(V))==dim

    def pack(parts):
        return sum(z<<(k*A) for k,z in enumerate(parts))
    labels={}
    for b in reps:
        for v in product(images,repeat=q):
            lam=pack([d^b for d in v])
            f=[images[d] for d in v]
            grad=pack([f[k]^(f[k-1] if k or cyc else 0) for k in range(q)])
            l=tag(T.size,lam)
            u=tag(0,lam)
            z0,z=T.solve(l)
            u0,_=T.solve(u)
            assert z0==u0==0
            labels[lam]=(z,T.char(u),grad)
    assert len(labels)==1<<dim
    field,flip=integer_weight(V,x,y)
    amplitudes=[x**i*y**(V-i) for i in range(V+1)]
    raw=0
    for lam,(z,_,_) in labels.items():
        left=amplitudes[lam.bit_count()]
        for u,(_,ch,grad) in labels.items():
            neg=(z&ch).bit_count()%2
            assert neg==(lam&grad).bit_count()%2
            raw+=(-1 if neg else 1)*left*flip[u.bit_count()]

    allbits=(1<<A)-1
    D=[diff(f,n,p) for f in range(1<<A)]
    physical=0
    fields=0
    for f in product(range(1<<A),repeat=q):
        for eps in range(2 if cyc else 1):
            cost=sum((f[k]^(f[k-1] if k or cyc else 0)^(allbits if k==0 and eps else 0)).bit_count()
                     for k in range(q))
            for b in reps:
                fields+=1
                defects=sum((D[z]^b).bit_count() for z in f)
                physical+=field[cost]*flip[defects]
    den=(1<<(n+p-1))**q*(2 if cyc else 1)
    assert physical==den*raw
    if q==1:
        assert strip(n,p,r,s)==Fraction(raw,scale)
    print((m,n,p),q,'periodic' if cyc else 'open',len(labels),'fields',fields,'OK',flush=True)
    return dict(box=[m,n,p],active=q,periodic=cyc,t=str(Fraction(r,s)),
                flag_dimension=dim,labels=len(labels),spin_sums=fields,
                normalized=str(Fraction(raw,scale)),projection_denominator=den)


def matmul(a,b):
    bt=list(zip(*b))
    return [[sum(x*y for x,y in zip(row,col)) for col in bt] for row in a]


def strip(n,p,r,s):
    x,y=powers(r,s)
    field,flip=integer_weight(n,x,y)
    N=1<<n
    def walls(a):
        return (a^(((a<<1)|(a>>(n-1)))&(N-1))).bit_count()
    M=[[field[i.bit_count()]*flip[walls(i^j)] for j in range(N)] for i in range(N)]
    out=[[int(i==j) for j in range(N)] for i in range(N)]
    e=p
    while e:
        if e&1:
            out=matmul(out,M)
        e//=2
        if e:
            M=matmul(M,M)
    return Fraction(sum(out[i][i] for i in range(N)),(1<<(n+p-1))*y**(3*n*p))


def width_two(p,r,s):
    x,y=powers(r,s)
    den=y**(3*2)
    a=2*(y*y+x*x)
    b=2*(y*y-x*x)
    tr=(a+b)*y**4
    det=a*b*(y**8-(y*y-x*x)**4)
    m,z=2,tr
    for _ in range(2,p+1):
        m,z=z,tr*z-det*m
    return Fraction(z,(1<<(1+p))*den**p)


def main():
    data=[check(*args) for args in [(2,2,2,1),(2,3,3,1), (3,2,3,2),
           (2,2,2,2),(2,2,3,2),(3,2,2,3),(3,2,2,3,-2,5),(2,2,2,2,0,1)]]
    strips=[]
    for n,p in [(2,2),(2,6),(2,11),(2,64),(3,5),(4,7)]:
        f=strip(n,p,1,3)
        if n==2:
            assert f==width_two(p,1,3)
        if p<8:
            assert f==strip(p,n,1,3)
        strips.append(dict(shape=[n,p],normalized=str(f)))
    Path(__file__).with_suffix('.json').write_text(
        json.dumps(dict(tests=data,strips_at_one_third=strips),indent=2)+'\n',encoding='utf8')


if __name__=='__main__':
    main()
