"""Axis scans for both levels of the periodic face projection.
All scalar fields are packed as one bit per coarse cell.
"""
from itertools import product
from math import prod
from functools import reduce
from operator import xor
from pathlib import Path
from random import Random
import json


def add(values):
    return reduce(xor,values,0)


def rank(words):
    p={}
    for w in words:
        while w:
            k=w.bit_length()
            if k not in p:
                p[k]=w
                break
            w ^= p[k]
    return len(p)


def dot(x,y):
    return (x&y).bit_count()%2


def syndrome(v):
    return [add(v[b] for b in range(8) if b>>i&1) for i in range(3)]+[add(v)]


def representative(tag,full):
    x,y,z,t=tag
    r=[(x if b&1 else x^full)&(y if b&2 else y^full)&(z if b&4 else z^full)
       for b in range(8)]
    r[0]^=t^full
    return r


def arraysum(a,b):
    return [x^y for x,y in zip(a,b)]


class Scan:
    def __init__(self,shape):
        self.shape=shape
        self.N=prod(shape)
        self.all=(1<<self.N)-1
        self.stride=[prod(shape[:i]) for i in range(3)]
        self.initial=[sum(1<<j for j in range(self.N) if j//s%L==0)
                      for s,L in zip(self.stride,shape)]
        self.final=[m<<(s*(L-1)) for m,s,L in zip(self.initial,self.stride,shape)]

        self.broadcast=[sum(1<<(s*k) for k in range(L))
                        for s,L in zip(self.stride,shape)]
        self.steps=[]
        for i,(s,L) in enumerate(zip(self.stride,shape)):
            d,stages=1,[]
            mask=self.initial[i]
            while d<L:
                stages.append((s*d,self.all^mask,self.all^(mask<<(s*(L-d)))))
                mask |= mask<<(s*d)
                d*=2
            self.steps.append(stages)

    def shift(self,i,x,back=False):
        s=self.stride[i]
        n=s*(self.shape[i]-1)
        if back:
            return ((x&~self.final[i])<<s)|(x>>n&self.initial[i])
        return ((x&~self.initial[i])>>s)|((x&self.initial[i])<<n)

    def D(self,i,x):
        return x^self.shift(i,x)

    def P(self,i,x,transpose=False):
        # Doubling version of exclusive prefix or suffix; all lines in parallel.
        y=x
        for shift,forward,back in self.steps[i]:
            y ^= (y>>shift & back) if transpose else (y<<shift & forward)
        return y^x

    def J(self,i,x):
        return x^self.D(i,self.P(i,x))

    def K(self,i,x):
        return (x&self.initial[i])*self.broadcast[i]

    def view(self,v,back=False):
        # B(i) corner b is A(i+b) corner 7-b.
        out=[0]*8
        for b in range(8):
            a=v[b if back else 7-b]
            for i in range(3):
                if b>>i&1:
                    a=self.shift(i,a,back)
            out[7-b if back else b]=a
        return out

    def tag(self,v):
        return syndrome(v)+syndrome(self.view(v))

    def source(self,tag):
        a=representative(tag[:4],self.all)
        b=arraysum(tag[4:],syndrome(self.view(a)))
        return a,[q^b[3] for q in b[:3]],b[3]

    def tests(self,tag):
        _,q,t=self.source(tag)
        checks=[]
        for i in range(3):
            h=t^self.D(i,q[i])
            checks.extend(self.J(j,h) for j in range(3) if j!=i)
            checks.append(dot(q[i],self.initial[i]))
        return checks

    def solve(self,tag):
        a,q,t=self.source(tag)
        g=0
        for i in range(3):
            j,k=(i+1)%3,(i+2)%3
            g ^= self.P(j,self.P(k,q[i]))
            u=self.P(j,self.P(k,t^self.D(i,q[i])))
            u ^= self.J(i,self.K(j,self.P(k,q[j]))^self.K(k,self.P(j,q[k])))
            b=self.shift(i,u,True)
            for h in range(8):
                if not h>>i&1:
                    a[h]^=b
        return [v^g for v in a]

    def dual(self,r):
        return arraysum(representative(r[:4],self.all),
                        self.view(representative(r[4:],self.all),True))

    def phase(self,tag,r):
        a,q,t=self.source(tag)
        b=self.dual(r)
        value=add(dot(x,y) for x,y in zip(a,b))
        total=add(b)
        for i in range(3):
            j,k=(i+1)%3,(i+2)%3
            U=self.shift(i,add(b[h] for h in range(8) if not h>>i&1))
            value ^= dot(self.P(j,q[i]),self.P(k,total,True))
            value ^= dot(self.P(j,t^self.D(i,q[i])),self.P(k,U,True))
            # J_i transpose copies the terminal plane to every slice.
            T=((U&self.final[i])>>((self.shape[i]-1)*self.stride[i]))*self.broadcast[i]
            value ^= dot(self.K(j,self.P(k,q[j]))^self.K(k,self.P(j,q[k])),T)
        return value

    def pack(self,v):
        return sum(x<<(self.N*j) for j,x in enumerate(v))

    def unit(self,k):
        return [1<<(k%self.N) if k//self.N==a else 0 for a in range(8)]


def verify(shape):
    torus=Scan(shape)
    N=torus.N
    m,n,p=shape
    dim=2*(m*n+m*p+n*p-m-n-p)+4
    cols=[torus.unit(i) for i in range(8*N)]
    tags=[torus.tag(v) for v in cols]
    assert rank(torus.pack(tag) for tag in tags)==8*N-dim
    assert rank(torus.pack(torus.tests(v)) for v in cols)==dim
    for v in tags:
        assert not any(torus.tests(v)) and torus.tag(torus.solve(v))==v
    count=0
    rng=Random(42)
    for theta in range(100):
        v,w=([rng.getrandbits(N) for _ in range(8)] for _ in range(2))
        tag,r=map(torus.tag,(v,w))
        direct=add(dot(x,y) for x,y in zip(v,torus.dual(r)))
        assert torus.phase(tag,r)==direct
        count+=direct
    return dict(shape=shape,tag_rank=8*N-dim,check_rank=dim,unit_tests=8*N,negative_of_100=count)


def witness(radius):
    L=4*(radius+1)
    T=Scan((2,L,L))
    def bit(x,y,z):
        return 1<<(x+2*(y+L*z))
    q=sum(bit(0,i,j) for i,j in product((0,L//2),repeat=2))
    tag=[0,0,0,0,q,0,0,0]
    z=T.solve(tag)
    assert T.tag(z)==tag
    endpoints=(L//4,3*L//4)
    probe=sum(bit(i,j,k) for i,j,k in product(range(2),endpoints,endpoints))
    assert dot(z[7],probe)==1
    for j in endpoints:
        assert min(abs(j-r) for r in (0,L//2,L))>radius
    return dict(shape=T.shape,radius=radius,corner_xor=1)


if __name__=='__main__':
    rows=[verify(shape) for shape in [(1,1,1),(2,1,1),(2,2,2),(2,3,4),(3,3,3),
                                      (4,4,4),(5,4,3),(4,6,6),(6,6,6),(5,7,8)]]
    print(rows)
    rows=dict(tests=rows,obstruction=[witness(r) for r in (0,2,5,9)])
    Path(__file__).with_suffix('.json').write_text(json.dumps(rows,indent=2)+'\n')

