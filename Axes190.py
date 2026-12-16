"""Radial shell coefficients in arbitrary integer dimension.
The same binomial-square lift controls the temporal walk returns.
"""
from math import comb
from collections import defaultdict
from CheckOrbit190 import save
from Walk190 import closed,feedback
def leading(r):return 4*(comb(2*r,r)-1)
def horizontal(r):return 8*((r+3)*comb(2*r,r-1)-r*(r+1))
def longitudinal(r):
    b=comb(2*r,r)
    return 4*(r*(2*r-1)*(b-1)+2*4**r+(2*r+1)*(2*r-6)*b//3)

def coeffs(d,L):
    # B[a][r] counts two ordered monotone length-r paths with equal endpoint
    # in an a-dimensional nonnegative orthant. Signs are not counted here.
    B=[[1]+[0]*L]
    F=[[0]*(L+1)]
    T=[[0]*(L+1)]
    Pos=[[1]+[0]*L]
    for j in range(1,d+2):
        B.append([sum(comb(r,i)**2*B[-1][r-i] for i in range(r+1)) for r in range(L+1)])
        Pos.append([sum(comb(r,i)**2*(1 if i==0 else 2)*Pos[-1][r-i]
                        for i in range(r+1)) for r in range(L+1)])
        f=[0]
        for r in range(1,L+1):
            f.append(B[-1][r]-sum(f[i]*B[-1][r-i] for i in range(1,r)))
        F.append(f)
        h=[sum(B[-1][a]*B[-1][r-a] for a in range(r+1)) for r in range(L+1)]
        T.append([r*(2*r-1)*B[-1][r]+sum(2*(i-1)*(2*i-1)*f[i]*h[r-i]
                    for i in range(1,r+1)) for r in range(L+1)])
    V={}
    def combine(q,r):
        return sum((-1)**(d-j)*2**j*comb(d,j)*q[j][r] for j in range(d+1))
    c=closed(d+1,L)
    for r in range(1,L+1):
        p=combine(B,r)
        assert p==Pos[d][r]
        t=combine(T,r)
        z=sum(comb(r,i)**2*(1 if i==0 else 2)*(r-i)*(r-i+1)*Pos[d-1][r-i]//(i+1)
              for i in range(r+1))
        h=2*d*z
        assert c[r]==comb(2*r,r)*B[d+1][r]
        V[r]=[p,h,t]
        if d==2:assert V[r]==[leading(r),horizontal(r),longitudinal(r)]
    return V,B[d],B[d+1],feedback(2*d+2,c)

def independent(d,R):
    # Track ordered pairs of directed paths on the signed lattice, without
    # decomposing by orthants. At each separation, carry the current length
    # of the unfinished interval. Accrued marks are linear, so only sums matter.
    zero=(0,)*d
    def move(z,all_steps=False):
        for a in range(d):
            for s in (-1,1):
                if all_steps or s*z[a]>=0:yield z[:a]+(z[a]+s,)+z[a+1:]
    def norm(z):return sum(map(abs,z))
    pairs={(zero,zero,0):(1,0)}
    steps={(None,zero):1}
    dots=[]
    for k in range(1,R+3):
        nb=defaultdict(int)
        for (a,b),v in steps.items():
            for c in move(b,True):
                if c!=a and norm(c)>=k-2:nb[b,c]+=v
        steps=nb
        w=defaultdict(int)
        for (_,b),v in nb.items():w[b]+=v
        dots.append(w)
        if k>R:continue
        row=defaultdict(lambda:[0,0])
        for (x,y,h),(a,b) in pairs.items():
            for u in move(x):
                for v in move(y):
                    if any(p*q<0 for p,q in zip(u,v)):continue
                    if sum(abs(p-q) for p,q in zip(u,v))>2*(R-k):continue
                    z=row[u,v,0 if u==v else h+1]
                    z[0]+=a
                    z[1]+=b+(2*h*(2*h+1)*a if u==v else 0)
        pairs=row
    p=sum(a for (x,y,_),(a,b) in pairs.items() if x==y)
    t=R*(2*R-1)*p+sum(b for (x,y,_),(a,b) in pairs.items() if x==y)
    assert p==sum(v**2 for x,v in dots[R-1].items() if norm(x)==R)
    h=2*sum(v*dots[R+1][x] for x,v in dots[R-1].items() if norm(x)==R)
    return [p,h,t]

def test():
    table={}
    for d in range(1,11):
        v,b,c,h=coeffs(d,24)
        top={1:8,2:6,3:5,4:4,5:3,6:2}.get(d,0)
        for r in range(1,top+1):assert independent(d,r)==v[r]
        table[d+1]=dict(radial=v,orthant=b,lift=c,return_numbers=h['closed'],independent=top)
        print(d+1,v[1],v[2],top,flush=True)
    save('Axes',table)
if __name__=='__main__':test()
