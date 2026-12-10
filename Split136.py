"""Resolve bulk directional coefficients by full-span two-bond cuts and free boxes."""
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
from time import monotonic
import argparse
import json
import numpy as np
from Reciprocal135_packed import transfer_maps, logarithm, extract

root=Path(__file__).resolve().parent


def dense(a,b,h,i,j,k):
    """[x^i y^j z^k] (log Z_{a,b,h}-log Z_{a,b,h-1}), squared activities."""
    # Transfer in the direction of the largest physical side to reduce live parity ports.
    def one(L,M,N,A,B,K):
        if L*M>=20:
            from Split136Orbit import free_orbit
            return free_orbit(L,M,N,A,B,K)
        ids,slots,updates=transfer_maps(L,M,2*A,2*B)
        e=(L-1)*M*N+(M-1)*L*N+(N-1)*L*M
        bits=(2*(A+B)*(4*e)**(2*(A+B+K))).bit_length()+2
        mask=(1<<(bits*(K+1)))-1
        pop=np.fromiter((v.bit_count()//2 for v in range(1<<(L*M))),dtype=np.int8)
        shifts=[np.asarray([int(v)*bits for v in pop[s]],dtype=object) for s in ids]
        arr=[np.zeros(len(s),dtype=object) for s in ids]
        arr[slots[0,0]][0]=1
        for layer in range(1,N+1):
            for es in updates:
                for src,dst,p,r in es:
                    arr[dst][r]+=arr[src][p]
            if layer<N:
                for x,t in zip(arr,shifts):
                    np.left_shift(x,t,out=x)
                    np.bitwise_and(x,mask,out=x)
        moments={(u,v):int(arr[slots[u,v]][0]) for u,v in product(range(0,2*A+1,2),range(0,2*B+1,2))}
        value=extract(logarithm(moments,2*A,2*B,mask),K+1,bits)[K]
        return Fraction(value,2*(A+B))
    result=0
    for H,sign in [(h,1),(h-1,-1)]:
        dims=sorted([(a,i),(b,j),(H,k)])
        if min(v[0] for v in dims)<2: continue
        (L,A),(M,B),(N,K)=dims
        result+=sign*saved("free",(L,M,N,A,B,K),lambda:one(L,M,N,A,B,K))
    return result


def saturated(a,b,i,j,k):
    """Exact full longitudinal span k at z^k on the physical a by b plane."""
    # x is the a direction, y the b direction. Each slit plane carries a vertex pair.
    A,B=2*i,2*j
    def pmul(u,v):
        out=Counter()
        for (x,y),v1 in u.items():
            for (i0,j0),v2 in v.items():
                if x+i0<=A and y+j0<=B:
                    out[x+i0,y+j0]+=v1*v2
        return out
    def hbit(r,c): return 1<<(r*(b-1)+c)
    def vbit(r,c): return 1<<(r*b+c)
    refl=[tuple((a-1-r if dr else r)*b+(b-1-c if dc else c) for r,c in product(range(a),range(b)))
          for dr,dc in product(range(2),repeat=2)]
    @lru_cache(None)
    def orbit(s):
        pts=[]
        while s:
            v=s&-s; pts.append(v.bit_length()-1); s-=v
        return min(sum(1<<m[v] for v in pts) for m in refl)
    if (a-1)*(b-1)>=16:
        from Split136Plane import source_weights
        plane=source_weights(a,b,A,B)
    else:
        hcycles=np.zeros(1,dtype=np.int32)
        vcycles=hcycles.copy()
        for r,c in product(range(a-1),range(b-1)):
            hcycles=np.concatenate((hcycles,hcycles^(hbit(r,c)|hbit(r+1,c))))
            vcycles=np.concatenate((vcycles,vcycles^(vbit(r,c)|vbit(r,c+1))))
        tree=[(sum(hbit(r,t) for t in range(c)),sum(vbit(t,0) for t in range(r)))
              for r,c in product(range(a),range(b))]
        bits=max(a*(b-1),(a-1)*b)
        pop=np.fromiter((v.bit_count() for v in range(1<<bits)),dtype=np.int32)
        @lru_cache(None)
        def plane(s):
            h=v=0
            while s:
                t=s&-s; x,y=tree[t.bit_length()-1]; h^=x; v^=y; s-=t
            xy=pop[vcycles^v]*(bits+1)+pop[hcycles^h]
            arr=np.bincount(xy,minlength=(bits+1)**2).reshape(bits+1,bits+1)
            return {(int(x),int(y)):int(arr[x,y]) for x,y in zip(*arr[:A+1,:B+1].nonzero())}
    groups=defaultdict(list)
    for s,t in combinations(range(a*b),2):
        m=(1<<s)|(1<<t); groups[orbit(m)].append(m)
    reps=sorted(groups); n=len(reps)
    kernel=defaultdict(lambda:np.zeros((n,n),dtype=np.uint64))
    start=np.zeros((n,A+1,B+1),dtype=np.uint64)
    for u,s in enumerate(reps):
        for (x,y),v in plane(s).items(): start[u,x,y]=v
        for v,t in enumerate(reps):
            for mark,count in Counter(orbit(s^p) for p in groups[t]).items():
                for deg,val in plane(mark).items(): kernel[deg][u,v]+=np.uint64(count*val)
    unit=plane(0)
    inv={(0,0):1}
    for x,y in product(range(A+1),range(B+1)):
        if x+y:
            inv[x,y]=-sum(v*inv[x-i0,y-j0] for (i0,j0),v in unit.items() if i0+j0 and i0<=x and j0<=y)
    powers=[]; scale=inv; vec=start.copy()
    for length in range(1,k+1):
        moments=Counter()
        for n0,s in enumerate(reps):
            right={(int(x),int(y)):int(vec[n0,x,y]) for x,y in zip(*vec[n0].nonzero())}
            for key,v in pmul(plane(s),right).items():
                moments[key]+=len(groups[s])*v
        scale=pmul(scale,inv)
        powers.append(pmul(moments,scale))
        if length<k:
            dst=np.zeros_like(vec)
            for (x,y),mat in kernel.items():
                data=np.ascontiguousarray(vec[:,:A+1-x,:B+1-y]).reshape(n,-1)
                limit=int(mat.sum(axis=1).max())*int(data.max())+int(dst.max())
                assert limit<1<<64,(a,b,length,limit)
                dst[:,x:,y:]+=(mat@data).reshape(n,A+1-x,B+1-y)
            vec=dst
    connected=[]
    for n0,moment in enumerate(powers):
        cur=Counter(moment)
        for t in range(n0): cur.subtract(pmul(connected[t],powers[n0-1-t]))
        connected.append(cur)
    return Fraction(connected[-1][A,B])


def saved(kind,args,work):
    f=root/("Split136."+kind+"."+"-".join(map(str,args))+".json")
    if f.exists(): return Fraction(json.loads(f.read_text())["value"])
    t=monotonic()
    value=Fraction(work())
    f.write_text(json.dumps({"kind":kind,"args":args,"value":str(value)})+"\n")
    print(kind,args,str(value),f"{monotonic()-t:.2f}s",flush=True)
    return value


def solve(i,k):
    # c_{i,k,k}: if both equal-grade spans are <k count using low. For the
    # other terms, exchange those axes, selecting a cut direction of span k.
    low=high=0
    rotate_low=(i==k-1 and i>=4)
    lower_side=i if rotate_low else i+1
    for a,sa in [(lower_side,1),(lower_side-1,-1)]:
        for b,sb in [(k,1),(k-1,-1)]:
            low+=sa*sb*dense(a,b,k,i,k,k)
    if rotate_low:
        for b,sb in [(k,1),(k-1,-1)]:
            for c,sc in [(k,1),(k-1,-1)]:
                low+=sb*sc*saved("sat",(b,c,k,k,i),lambda:saturated(b,c,k,k,i))
    for a,sa in [(i+1,1),(i,-1)]:
        if i<=k:
            for b,sb in [(k+1,1),(k-1,-1)]:
                high+=sa*sb*saved("sat",(a,b,i,k,k),lambda:saturated(a,b,i,k,k))
    if i>k:
        # Decompose the longer third-direction difference as first difference
        # at side i plus exact span i. Rotate the latter to the transfer axis.
        for b,sb in [(k+1,1),(k-1,-1)]:
            for a,sa in [(i,1),(i-1,-1)]:
                high+=sa*sb*saved("sat",(a,b,i,k,k),lambda:saturated(a,b,i,k,k))
            for c,sc in [(k+1,1),(k,-2),(k-1,1)]:
                high+=sb*sc*saved("sat",(c,b,k,k,i),lambda:saturated(c,b,k,k,i))
    return low,high


def distinct(i,j,k):
    """Three distinct directions: (A_y+B_y)(A_z+B_z)=A_y A_z+B_y A_z+C_y B_z."""
    assert i<j<k
    low=yfull=zfull=0
    for a,sa in [(i+1,1),(i,-1)]:
        for b,sb in [(j,1),(j-1,-1)]:
            low+=sa*sb*dense(a,b,k,i,j,k)
        for c,sc in [(k,1),(k-1,-1)]:
            yfull+=sa*sc*saved("sat",(a,c,i,k,j),lambda:saturated(a,c,i,k,j))
        for b,sb in [(j+1,1),(j,-1)]:
            zfull+=sa*sb*saved("sat",(a,b,i,j,k),lambda:saturated(a,b,i,j,k))
    return low,yfull,zfull


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("i",type=int); parser.add_argument("k",type=int)
    parser.add_argument("last",nargs="?",type=int)
    args=parser.parse_args()
    if args.last is None:
        x,y=solve(args.i,args.k)
        print("bulk",args.i,args.k,args.k,"low",x,"saturated",y,"total",x+y,flush=True)
    else:
        x,y,z=distinct(args.i,args.k,args.last)
        print("bulk",args.i,args.k,args.last,"low",x,"yfull",y,"zfull",z,"total",x+y+z,flush=True)
