"""Check the two-by-two subfamily against signed physical layer masks, for all K.
Interpolation uses N+1 exact integer values for homogeneous degree N in a,b.
"""
from Modes171 import basis
from collections import Counter
from pathlib import Path
import json

def mult(x,y):
    a,b,c,d=x;u,v,w,z=y
    return a*u+b*w,a*v+b*z,c*u+d*w,c*v+d*z

def power(t,k):
    z=(1,0,0,1)
    for _ in range(k): z=mult(z,t)
    return z

def value(n,k,a,b):
    f=a**4+6*a*a*b*b+b**4
    g=(a*a-b*b)**2
    odd=4*a*b*(a*a+b*b)
    T=f*f+g*g,f*g+g*g,f*g+g*g,2*g*g
    Z=mult(power(T,n-k),power(T[::-1],k))
    d=Z[0]+Z[3]+(0 if k and k!=n else odd**(2*n))
    assert d%4**n==0
    return d//4**n

def check(n):
    w,h=2*n,4
    N=w*h
    _,_,_,_,words=basis(w,h)
    data=[]
    for k in range(n//2+1):
        t=sum(1<<(y*h+z) for y in range(2*k) for z in [0,1])
        c=Counter()
        for x in words:c[x.bit_count()]+=(-1)**((x&t).bit_count())
        for a in range(1,N+2):
            assert sum(z*a**(N-d) for d,z in c.items())==value(n,k,a,1)
        data.append(dict(k=k,mask=hex(t),polynomial=sorted(c.items()),at_two=value(n,k,2,1)))
    assert all(x['at_two']>y['at_two'] for x,y in zip(data,data[1:]))
    print(w,h,'full modes',len(words),'subfamily',len(data),flush=True)
    return data
if __name__=='__main__':
    Path(__file__).with_suffix('.json').write_text(json.dumps([check(n) for n in range(2,6)],indent=1)+'\n')

