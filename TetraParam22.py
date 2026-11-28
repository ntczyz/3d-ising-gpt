from collections import Counter
from itertools import product
import sympy as sp
a,b,c=sp.symbols('a b c')
order=(7,25,42,52)
def states(masks,src):
    v=Counter({(src,0,0,0):1})
    for m in masks:
        nxt=Counter()
        for (s,i,j,k),n in v.items():
            o=s&m
            for u in range(64):
                if u&m!=u:continue
                q=o.bit_count()+u.bit_count()
                if q%2:continue
                nxt[(s^o^u,i+(q==2),j+(q==4),k+(q==6))]+=n
        v=nxt
    return v
def residuals(src):
    p=states(order,src);q=states(order[::-1],src)
    return [sum((p[x]-q[x])*a**i*b**j*c**k for x in p.keys()|q.keys()
                for end,i,j,k in [x] if end==dest) for dest in range(64)]
if __name__=='__main__':
    r=residuals(0)
    for i in (3,5,6,9,15,63):
        print(i,sp.factor(r[i]))
