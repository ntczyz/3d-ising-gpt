"""Count short cubic-lattice polygons and evaluate the ordered hard-core bound."""
from math import cosh, exp, log, log1p, tanh

steps=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
def densities(limit):
    # Fix the root and first directed step. Cubic symmetry supplies six
    # choices, and each unrooted polygon has 2k directed rootings.
    closed=[0]*(limit+1)
    used={(0,0,0),(1,0,0)}
    def visit(x,y,z,n):
        if abs(x)+abs(y)+abs(z)>limit-n:
            return
        for dx,dy,dz in steps:
            p=(x+dx,y+dy,z+dz)
            if p==(0,0,0):
                if 4<=n+1<=limit:
                    closed[n+1]+=1
            elif n+1<limit and p not in used:
                used.add(p)
                visit(*p,n+1)
                used.remove(p)
    visit(1,0,0,1)
    counts={}
    for n,a in enumerate(closed):
        if a:
            assert 6*a%(2*n)==0
            counts[n]=6*a//(2*n)
    return counts

if __name__=="__main__":
    K=0.221654626
    t=tanh(K)
    ns=densities(14)
    assert ns=={4:3,6:22,8:207,10:2412,12:31754,14:452640}
    pressure=log(2)+3*log(cosh(K))
    for k,count in ns.items():
        penalty=sum((2*k*j*m/3)*(0.5 if j==k else 1)*log1p(t**j)
                    for j,m in ns.items() if j<=k)
        pressure+=count*log1p(t**k*exp(-penalty))
        print(k,count,pressure)
