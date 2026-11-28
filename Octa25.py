"""m-plus on [−r,r]^3 with exterior fixed plus; exact at exp(2K)=25/16."""
from fractions import Fraction
def magnet(r,a=25,b=16):
    n=2*r+1
    area=n*n
    size=1<<area
    def local(z,s):
        unlike=edges=0
        for y in range(n):
            for x in range(n):
                i=y*n+x
                spin=(s>>i)&1
                for xx,yy in ((x+1,y),(x,y+1)):
                    if xx<n and yy<n:
                        unlike+=spin^((s>>(n*yy+xx))&1)
                        edges+=1
                out=(x==0)+(x==n-1)+(y==0)+(y==n-1)+(z==0)+(z==n-1)
                unlike+=spin*out
                edges+=out
        return a**(edges-unlike)*b**unlike
    weights=[local(0,s) for s in range(size)]
    def layer(v,z):
        v=list(v)
        for i in range(area):
            delta=1<<i
            for s in range(size):
                if not (s&delta):
                    u,w=v[s],v[s+delta]
                    v[s],v[s+delta]=a*u+b*w,b*u+a*w
        return [w*local(z,s) for s,w in enumerate(v)]
    numerator=list(weights)
    for z in range(n):
        if z:
            weights=layer(weights,z)
            numerator=layer(numerator,z)
        if z==r:
            numerator=[-w if (s>>(n*r+r))&1 else w for s,w in enumerate(numerator)]
    return Fraction(sum(numerator),sum(weights))

if __name__=='__main__':
    for r in (0,1):
        print(r,float(magnet(r)))
