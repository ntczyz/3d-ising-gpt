"""Exact independent source-face and gap-generating-function checks, with transverse activities a,b."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from pathlib import Path
import json

def mask(i,j):
    return ((1<<(j-i))-1)<<i

def source(n,src,v):
    # Nonempty face masks of one side contributing a^2 have exactly one time run.
    masks=[0]+[mask(i,j) for i,j in combinations(range(n+1),2)]
    vs=[v**i for i in range(3*n+1)]
    a=[[F(0) for _ in range(2)] for _ in range(2)]
    for l,r in product(masks,repeat=2):
        a[int(l!=0)][int(r!=0)]+=vs[l.bit_count()+r.bit_count()+(src^l^r).bit_count()]
    return a

def mixed(a,b):
    return sum(a[i][j]*b[1-i][1-j] for i,j in product(range(2),repeat=2))

def face_value(n,marks,v):
    i,j,k,l=marks
    A,B,C=mask(i,j),mask(j,k),mask(k,l)
    M=lambda s,t:mixed(source(n,s,v),source(n,t,v))
    return M(0,A|C)-M(A,C)+M(A|B,B|C)-M(A|B|C,B)

def infinite_from_padded_faces(A,B,C,v):
    # Each exterior height contributes the finite geometric tail H_s.
    # Identical left/right padding makes the observable quadratic in X=u^s.
    u=v*v;nodes=[1,u,u*u]
    vals=[face_value(A+B+C+2*h,(h,h+A,h+A+B,h+A+B+C),v) for h in range(3)]
    return sum(value*nodes[(i+1)%3]*nodes[(i+2)%3]/
               ((nodes[i]-nodes[(i+1)%3])*(nodes[i]-nodes[(i+2)%3]))
               for i,value in enumerate(vals))

def tri(n,marks,v,infinite=False):
    i,j,k,l=marks;u=v*v
    H=lambda s: u/(1-u) if infinite else sum(u**h for h in range(1,s+1))
    hL,hR=H(i),H(n-l)
    acc=0
    for e,f,g in product(range(i,j),range(j,k),range(k,l)):
        part=(j-e)*u**(f-j)+sum(u**h for h in range(f-j))
        acc+=u**(g-e-1)*(e-i+1+hL)*(l-g+hR)*(g-f)*part
    return 4*v**(j-i+l-k)*(1-u)**3*acc

def coeff_infinite(A,B,C,v):
    u=v*v
    def ext(n):
        return sum((n-h+1)*u**h for h in range(n+1))
    def mid(n):
        return sum(comb(n-h+2,2)*u**(n-h)*(u*u)**h for h in range(n+1))
    value=0
    for i,j in product(range(2),repeat=2):
        m,n,k=A-1-i,B-1-i-j,C-1-j
        if min(m,n,k)>=0:value+=(-u*u)**(i+j)*ext(m)*ext(k)*mid(n)
    return 4*(1-u)*u*v**(A+C)*value

def run():
    count=0
    for v in (F(1,3),F(2,5)):
        for n in range(3,9):
            srcs={mask(i,j) for i,j in combinations(range(n+1),2)}|{0}
            def rectsrc(s):
                if s not in cache:cache[s]=source(n,s,v)
                return cache[s]
            cache={s:source(n,s,v) for s in srcs}
            for i,j,k,l in combinations(range(n+1),4):
                A,B,C=mask(i,j),mask(j,k),mask(k,l)
                P=lambda s,t:mixed(rectsrc(s),rectsrc(t))
                face=P(0,A|C)-P(A,C)+P(A|B,B|C)-P(A|B|C,B)
                assert face==tri(n,(i,j,k,l),v)>0
                assert tri(n,(i,j,k,l),v,True)==coeff_infinite(j-i,k-j,l-k,v)>0
                count+=1
    v=F(1,3)
    sample=[]
    for a,b,c in [(1,1,1),(1,2,1),(1,3,1),(1,2,3),(3,2,1),(2,3,4)]:
        exact=infinite_from_padded_faces(a,b,c,v)
        assert exact==coeff_infinite(a,b,c,v)
        sample.append({'gaps':[a,b,c],'finite_free':str(tri(a+b+c,(0,a,a+b,a+b+c),v)),
                       'infinite':str(exact),'padded_source_check':True})
    out={'finite_exact_tests':count,'infinite_generator_tests':count,'sample_v':str(v),'samples':sample}
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(out))

if __name__=='__main__':run()
