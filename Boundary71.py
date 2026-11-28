"""Exact boundary-conditioned layer gain at q=a/b, in round-68 normalization."""
from fractions import Fraction as F
from Collective70 import plane

def run(r,c,a,b,depth,show=True):
    ws=plane(r,c,a,b)
    N=r*c; states=range(len(ws)); z=sum(ws)
    den=z*(a+b)**N
    def apply(v):
        w=[x*y for x,y in zip(v,ws)]
        for i in range(N):
            h=1<<i
            for j in states:
                if not(j&h):
                    x,y=w[j],w[j+h]
                    w[j],w[j+h]=2*(b*x+a*y),2*(a*x+b*y)
        return w
    v=[1]*len(ws)
    checker=sum(1<<j for j in range(N) if (j//c+j%c)%2)
    last=None
    for m in range(depth):
        w=apply(v)
        lo=min(states,key=lambda j:F(w[j],v[j]))
        hi=max(states,key=lambda j:F(w[j],v[j]))
        assert w[hi]*v[0]==w[0]*v[hi]
        lower=F(sum(x*y for x,y in zip(w,ws)),den*sum(x*y for x,y in zip(v,ws)))
        upper=F(w[0],den*v[0])
        if last:
            assert last[0]<=lower<=upper<=last[1]
        last=lower,upper
        if show and m in (0,1,2,3,7,15,depth-1):
            print(r,c,m+1,'min=checker',w[lo]*v[checker]==w[checker]*v[lo],
                  'lb ub',float(lower),float(upper))
        v=w
    return last

if __name__=='__main__':
    for r,c in ((2,3),(3,3),(3,4)):
        run(r,c,9,14,20)
