"""Numerical cross-check on the physical symmetric transfer matrix, without Feedback35's expansion."""
from mpmath import mp
from Bands34 import edges
from Feedback35 import calc

def check(w):
    t=mp.mpf("0.0001")
    bonds=edges(w)
    ex=calc(2*w,bonds)
    sources=[s for s in range(4**w) if not s.bit_count()%2]
    h=[mp.mpf(0)]*4**w
    h[0]=mp.mpf(1)
    for i,j in bonds:
        mask=(1<<i)|(1<<j)
        h=[v+t*h[s^mask] for s,v in enumerate(h)]
    matrix=mp.matrix([[t**((s.bit_count()+r.bit_count())//2)*h[s^r] for r in sources] for s in sources])
    vals,vecs=mp.eigsy(matrix)
    for j,(lead,pred) in enumerate(ex[1:],1):
        k=2*j
        mass=sum(vecs[0,i]**2 for i,v in enumerate(vals) if t**(k+1)<v<t**(k-1))
        feedback=(mass/t**(2*k)-lead)/t**2
        print(w,k,mp.nstr(feedback,14),pred)
        assert abs(feedback-pred)<mp.mpf("0.001")

if __name__=="__main__":
    mp.dps=96
    for width in (1,2,3): check(width)
