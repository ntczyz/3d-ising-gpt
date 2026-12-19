"""Independent integer transfer test of Li et al., submission 8459785, Appendix A.
Run python -B Boxes228.py 12 . Standard Python suffices.
Each state retains only the last a*b bits. The number of occupied spins
still on the frontier is implicit, so it is charged when a spin leaves.
"""
from math import comb
from itertools import combinations_with_replacement
import sys, json

def box(a,b,c,N):
    V=a*b*c
    J=min(N,V)
    # Total counts at order k never exceed binom(V,k) in the final table.
    # Intermediate counts fix the mask and the number of forgotten spins.
    bits=comb(V,min(J,V//2)).bit_length()
    stride=3*J+1
    step=bits*stride
    cuts=[(1<<((j+1)*step))-1 for j in range(J+1)]
    # There are at most 3*J occupied-occupied bonds (coordination six).
    # The possible bit carry is only from additions, never subtraction.
    area=a*b
    top=1<<(area-1)
    degree=bytearray(k.bit_count() for k in range(top))
    d=[1]
    for i in range(V):
        m=(1 if i%a else 0)|(1<<(a-1) if (i//a)%b else 0)
        new=[0]*min(2*top,2*len(d))
        if i<area:
            for k,w in enumerate(d):
                if not w: continue
                new[2*k]=w
                if degree[k]<J:
                    new[2*k+1]=w<<((m&k).bit_count()*bits)
        else:
            # Shift by step to remove the frontier bit at distance area.
            # It contributes one extra bond iff it and the new bit are 1.
            for k in range(top):
                A=d[k];B=d[k+top]
                if not (A or B):continue
                r=J-degree[k]
                B=B<<step
                new[2*k]=(A+B)&cuts[r]
                if r>0:
                    new[2*k+1]=((A+(B<<bits))<<((m&k).bit_count()*bits))&cuts[r-1]
        d=new
    total=sum(w<<(k.bit_count()*step) for k,w in enumerate(d) if w)
    limb=(1<<bits)-1
    rows=[]
    for j in range(N+1):
        counts=[0]*(3*j+1)
        if j<=J:
            for e in range(stride):
                val=(total>>(j*step+e*bits))&limb
                if val:
                    assert e<=3*j
                    counts[3*j-e]=val
        assert sum(counts)==comb(V,j),(a,b,c,j)
        rows.append(counts)
    assert total>>((J+1)*step)==0
    return rows

def subtract_product(d,f,g):
    for j,t in enumerate(f):
        if t:
            for k,s in enumerate(g):
                if s:d[j+k]-=t*s

def tlog(rows):
    # Return m[t^m]log Q as a polynomial in y.
    h=[[0]]
    for n in range(1,len(rows)):
        a=[n*t for t in rows[n]]
        for i in range(1,n):
            subtract_product(a,rows[n-i],h[i])
        h.append(a)
    return h

def row_crop(G):
    # (4.26), with n exact divisions by 1-y checked individually.
    P=[[]]
    for n in range(1,len(G)):
        c=[comb(2*n,n)//2]+[0]*(3*n)
        for j in range(1,n+1):
            t=comb(2*n,n+j)
            for k,b in enumerate(G[j]):c[k]+=t*b
        for _ in range(n):
            for k in range(1,len(c)):c[k]+=c[k-1]
            assert c.pop()==0
        assert len(c)==2*n+1
        P.append(c)
    return P

def solve(N):
    G=[[0]*(3*j+1) for j in range(N+1)]
    count=0
    for a,b,c in combinations_with_replacement(range(1,N+1),3):
        r=N+2-a-b-c
        if not 0<=r<=5:continue
        factor=(1 if a==c else 3 if (a==b or b==c) else 6)*(-1)**r*comb(5,r)
        h=tlog(box(a,b,c,N))
        count+=1
        for j in range(1,N+1):
            for k,v in enumerate(h[j]):G[j][k]-=factor*v
    P=row_crop(G)
    assert P[1:4]==[[1,1,1],[3,6,9,8,7],[10,30,60,85,105,84,64]][:min(3,N)]
    return dict(order=N,boxes=count,G=G,Pal=P)

if __name__=='__main__':
    N=int(sys.argv[1]) if len(sys.argv)>1 else 12
    print(json.dumps(solve(N),separators=(',',':')))
