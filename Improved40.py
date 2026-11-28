"""Local edge/interior defect cancellation on a free 2 by W cross section."""
import Collective39 as m
from Crossing39 import defect, product

def compute(w,degree):
    m.N,m.D=2*w,degree
    m.M=1<<m.N
    m.edges=[3<<(2*i) for i in range(w)]+[5<<i for i in range(2*w-2)]
    v=[[int(i==k==0) for k in range(degree+1)] for i in range(m.M)]
    for _ in range(degree//2+1):
        v=m.transfer(v)
    den=product(v[0],v[0])
    series=[]
    for j in range(w//2):
        a=2*j
        raw=defect(v,(a,a+2,a+3,a+1))
        for k in range(degree+1):
            raw[k]-=sum(den[i]*raw[k-i] for i in range(1,k+1))
        series.append(raw)
    return series

if __name__=='__main__':
    for w in range(4,7):
        rows=compute(w,24)
        print(w, [r[16::2] for r in rows])
        print('interior minus twice edge',[[v-2*u for u,v in zip(rows[0][16::2],r[16::2])] for r in rows[1:]])
