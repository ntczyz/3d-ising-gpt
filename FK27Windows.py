"""Uniform-K three-comb windows and growth, with rational Collatz intervals."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import log,log1p
import numpy as np
from FK26Growth import endpoints, matrix, root, log_interval

def product_matrix(word,t):
    m=np.eye(4,dtype=object)
    for i in word:m=m@matrix(t,i)
    return m

def bounds(word,t,it=4):
    m=product_matrix(word,t)
    v=np.array([F(1)]*4,dtype=object)
    for _ in range(it): v=m@v
    rats=[q/p for q,p in zip(m@v,v)]
    grid=10**40
    return F((min(rats)*grid).__floor__(),grid),F((max(rats)*grid).__ceil__(),grid)

def pressure(word,ends):
    l,u=(bounds(word,t)[i] for i,t in enumerate(ends))
    return log_interval(l)[0]/len(word),log_interval(u)[1]/len(word)

def frequencies(word,n):
    return Counter(''.join(word[(j+k)%len(word)] for k in range(n)) for j in range(len(word)))

def words(k):
    y='A'*k+'B'*(2*k+1)+'A'*k
    return 'AA'+y+y,('A'+y)*2

if __name__=='__main__':
    ends=list(endpoints())
    for k in range(1,6):
        w,v=words(k)
        assert all(frequencies(w,n)==frequencies(v,n) for n in range(1,2*k+2))
        assert frequencies(w,2*k+2)!=frequencies(v,2*k+2)
        if k<=2:
            a,b=pressure(w,ends);c,d=pressure(v,ends)
            assert a>d
            print(k,w,v,'pressures',float(a),float(c),'gap',float(a-d),float(b-c))
    # -log theta = (log rho(A) + log rho(AB)/2) - log rho(AAAB)/2
    a,b=pressure('AAAB',ends)
    lo,hi=ends
    ref=[]
    for alt in (False,True):
        x=root(lo**2,alt)[0];y=root(hi**2,alt)[1]
        ref.append((log_interval(x)[0],log_interval(y)[1]))
    (x,X),(y,Y)=ref
    print('mixed-interface penalty, -log theta',float(x+y-2*b),float(X+Y-2*a))

