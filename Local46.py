"""Pinned plus columns, exact formal series for the transverse transfer."""
from fractions import Fraction as Q
from itertools import product

def transfer(sites, r, order):
    count = 1 << len(sites)
    bonds = [(1 << i) | (1 << j) for i,p in enumerate(sites)
             for j,v in enumerate(sites[:i]) if sum(abs(a-b) for a,b in zip(p,v)) == 1]
    size = [s.bit_count() for s in range(count)]
    d = [r**(4*size[s]-2*sum(s&e == e for e in bonds)) for s in range(count)]
    f = [[Q(0)]*(order+1) for _ in range(count)]
    f[0][0] = 1
    lam = [Q(1)]+[Q(0)]*order
    for n in range(order+1):
        if n:
            lam[n] = sum(f[u][n-size[u]] for u in range(1,count) if size[u]<=n)
        for s in range(1,count):
            rhs = sum(f[u][n-size[u & ~s]] for u in range(count)
                      if u!=s and size[u & ~s]<=n)
            f[s][n] = (d[s]*rhs-sum(lam[k]*f[s][n-k] for k in range(1,n+1)))/(1-d[s])
    return f, d, bonds

def local_first(f,d,bonds):
    b=[Q(0)]*len(f)
    for s in range(1,len(f)):
        sub=[u for u in range(s+1) if u&s == u]
        near={e & ~s for e in bonds if (e&s).bit_count()==1}
        cov=sum(f[u|j][0]-f[u][0]*f[j][0] for u in sub for j in near)
        inside=sum(f[1<<j][0] for j in range(s.bit_length()) if s>>j&1)
        b[s]=(d[s]*(sum(b[u] for u in sub[:-1])+cov)-inside*f[s][0])/(1-d[s])
    return b

def run():
    for r in (Q(1,2),Q(25,39)):
        sites=list(product(range(2),range(3)))
        f,d,bonds=transfer(sites,r,1)
        assert local_first(f,d,bonds)==[row[1] for row in f]
        prev=None
        for n in range(1,7):
            row=transfer([(i,0) for i in range(n)],r,5)[0][1]
            if prev is not None:
                dist=n-1
                assert row[:dist]==prev[:dist] and row[dist]>prev[dist]
                print(str(r),dist,float(row[dist]-prev[dist]))
            prev=row

if __name__=='__main__':
    run()

def endpoint_second(sites,r):
    # Only masks with |S|+remaining order <= 3 feed the endpoint.
    from itertools import combinations
    masks=sorted(sum(1<<i for i in u) for p in range(4)
                 for u in combinations(range(len(sites)),p))
    f={(0,0):Q(1),(0,1):Q(0),(0,2):Q(0)}
    lam=[Q(1)]
    for k in range(3):
        if k:
            lam.append(sum(f[u,k-u.bit_count()] for u in masks if 0<u.bit_count()<=k))
        for s in masks[1:]:
            if s.bit_count()+k>3: continue
            pts=[sites[i] for i in range(len(sites)) if s>>i&1]
            e=sum(abs(x-a)+abs(y-b)==1 for (x,y),(a,b) in combinations(pts,2))
            d=r**(4*len(pts)-2*e)
            rhs=sum(f[u,k-(u&~s).bit_count()] for u in masks
                    if u!=s and (u&~s).bit_count()<=k)
            f[s,k]=(d*rhs-sum(lam[j]*f[s,k-j] for j in range(1,k+1)))/(1-d)
    return f[1,2]

if __name__=='__main__':
    for r in (Q(1,2),Q(25,39)):
        def ball(n):
            return [(0,0)]+[(x,y) for x in range(-n,n+1) for y in range(-n,n+1)
                            if 0<abs(x)+abs(y)<=n]
        delta=endpoint_second(ball(2),r)-endpoint_second(ball(1),r)
        path=lambda n: endpoint_second([(i,0) for i in range(n)],r)
        assert delta==12*(path(3)-path(2))
        print('diamond distance 2: exact multiplicity 12 at',r)
