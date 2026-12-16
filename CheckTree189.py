"""Pfaffian sign check, for all edge sets on finite plane test cases.
The signed convention is checked against direct spin enumeration.
"""
from fractions import Fraction as F
from math import prod
from TreeKernel189 import pf_minor,skew,walsh
from Planar189 import Kernel
from Build189 import save
def run():
    total=0
    cases=[]
    for w,h in ((1,2),(2,2),(2,3),(3,3)):
        for sign in (1,-1):
            L=2*w*h-w-h
            weights=[F(109,500) if sign==1 else F((-1)**i,(i%4)+3) for i in range(L)]
            if sign<0 and L>2:weights[1]=F(0)
            K=Kernel(w,h,weights)
            g=K.enumeration()
            if L==12:
                # Test a spanning tree, two elementary cycles, and deterministic
                # non-tree insertions. Keep full exhaustive tests for size <=7.
                choices=sorted(set(range(1<<8))|{3,15,57,0xfff,0xf0f,0xa55,0xff0})
            else:choices=range(1<<L)
            d=[1-v**2 for v in weights]
            scaled=[[d[i//2]*v for v in row] for i,row in enumerate(K.kernel)]
            pf=pf_minor(skew(scaled))
            for mask in choices:
                D=[i for i in range(L) if mask>>i&1]
                oriented=sum(3<<(2*i) for i in D)
                assert pf(oriented)==g[K.mask(D)]*prod(d[i] for i in D)
                total+=1
            cases.append(dict(shape=[w,h],sign=sign,count=len(choices)))
    save('Tree',dict(cases=cases,checks=total))
if __name__=='__main__':
    if not __debug__:raise ValueError('assertions required')
    run()
