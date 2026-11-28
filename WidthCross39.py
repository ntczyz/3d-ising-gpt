"""Independent physical transfer for the first width-dependent crossing term."""
import Collective39 as m
from Crossing39 import defect
for w in (2,3,4,5):
    m.N,m.D=2*w,16
    m.M=1<<m.N
    m.edges=[(1<<i)|(1<<(i^1)) for i in range(0,m.N,2)]+[
        (1<<i)|(1<<(i+2)) for i in range(m.N-2)]
    state=[[int(i==k==0) for k in range(m.D+1)] for i in range(m.M)]
    for _ in range(9):
        state=m.transfer(state)
    for j in range(w-1):
        a=2*j
        d=defect(state,(a,a+2,a+3,a+1))
        expected=20*(int(j>0)+int(j+2<w))
        assert d==[0]*16+[expected],(w,j,d)
        print(w,j,d[16])
