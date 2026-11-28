"""Face sources of an Ising cube, a two-row ladder and a closed-walk bound."""
from fractions import Fraction as Q
from math import cosh, log, sqrt, tanh, factorial

edges = [(x,x^(1<<i)) for x in range(8) for i in range(3) if not (x>>i)&1]
counts = [[0]*13 for _ in range(256)]
for bits in range(1<<12):
    mask=0
    for i,(a,b) in enumerate(edges):
        if (bits>>i)&1:
            mask ^= (1<<a)|(1<<b)
    counts[mask][bits.bit_count()] += 1

def poly(row,t):
    return sum(n*t**i for i,n in enumerate(row))
def conv(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            out[i+j]+=u*v
    return out
z,c,d,e=[counts[s] for s in (0,3,9,15)]
assert conv(z,e)==[2*x-y for x,y in zip(conv(c,c),conv(d,d))]

def walk_upper(c,d,L):
    # Root and orient the first step east. The final turn back into the
    # first direction carries one more turn/straight weight.
    dirs=[(1,0),(0,1),(-1,0),(0,-1)]
    paths={(1,0,0): Q(1)}
    total=0
    for n in range(2,L+1):
        nxt={}
        for (x,y,last),w in paths.items():
            for h in (last,(last+1)%4,(last-1)%4):
                dx,dy=dirs[h]
                key=x+dx,y+dy,h
                nxt[key]=nxt.get(key,0)+w*(d if last==h else c)
        paths=nxt
        if n%2==0:
            closed=sum(paths.get((0,0,h),0)*(d if h==0 else c) for h in (0,1,3))
            total+=4*closed/(2*n)
    b=2*c+d
    assert b<1 and L%2==0
    return total+2*b**(L+2)/((L+2)*(1-b*b))

if __name__=="__main__":
    K=0.221654626
    t=tanh(K)
    c0,d0=[poly(r,t)/poly(z,t) for r in (c,d)]
    lam=(1+d0*d0+sqrt((1-d0*d0)**2+4*c0**4))/2
    base=log(2)+3*log(cosh(K))+log(poly(z,t))/4
    # Bound tanh of the exact input decimal by rational Taylor inequalities.
    x=2*Q("0.221654626")
    s=sum(x**j/factorial(j) for j in range(13))
    exp_hi=s+x**13/factorial(13)/(1-x/14)
    lo,hi=Q(218,1000),Q(219,1000)
    assert lo<(s-1)/(s+1) and (exp_hi-1)/(exp_hi+1)<hi
    # Positive coefficients permit interval evaluation without GKS.
    cup,dup=[poly(r,hi)/poly(z,lo) for r in (c,d)]
    clo=poly(c,lo)/poly(z,hi)
    bound=walk_upper(cup,dup,10)
    assert bound<3*clo**4/(1+clo**4)
    print("pressure base, infinite ladder, upper on whole sheet construction:",
          base,base+log(lam)/8,base+float(bound)/4)
    print("full sheet correction upper per cube; cube basis lower:",float(bound),
          float(3*clo**4/(1+clo**4)))
