"""Modulo-prime finite-box vacuum transfer for R_(3,4) with compact port arrays."""
from pathlib import Path
from time import perf_counter
import argparse
import gc
import json
import numpy as np


def degrees(a_max,b_max,n):
    return [(a,n-a) for a in range(max(0,n-b_max),min(n,a_max)+1)]


class Geometry:
    def __init__(self,width,height,a_max,b_max):
        self.width,self.height,self.a_max,self.b_max=width,height,a_max,b_max
        sites=width*height
        dim=1 << (sites-1)
        edges=[]
        for y in range(height):
            for x in range(width):
                s=x+y*width
                for ok,step,da,db in [(x+1<width,1,1,0),(y+1<height,width,0,1)]:
                    if ok:
                        bits=((1 << s)^(1 << (s+step))) & (dim-1)
                        axes=tuple(sites-2-i for i in range(sites-1) if bits & (1 << i))
                        edges.append((bits,axes,da,db))
        self.edges=edges
        shape=(2,)*(sites-1)
        vac=np.zeros(shape,dtype=bool)
        vac.flat[0]=True
        reach={(0,0):vac}
        for n in range(1,a_max+b_max+1):
            for a,b in degrees(a_max,b_max,n):
                out=np.zeros(shape,dtype=bool)
                for _,axes,da,db in edges:
                    if a>=da and b>=db:
                        np.logical_or(out,np.flip(reach[a-da,b-db],axis=axes),out=out)
                reach[a,b]=out
        active={k:np.flatnonzero(x & reach[a_max-k[0],b_max-k[1]]).astype(np.int32)
                for k,x in reach.items()}
        del reach
        self.active=active
        self.r={k:np.array([((int(s).bit_count()+1)//2) for s in states],dtype=np.int8)
                for k,states in active.items()}
        self.neighbor={}
        self.lower={}
        lookup=np.empty(dim,dtype=np.int32)
        for (a,b),s in active.items():
            # Last index in each vector is a permanently zero sentinel.
            lookup.fill(s.size)
            lookup[s]=np.arange(s.size,dtype=np.int32)
            for ie,(flip,_,da,db) in enumerate(edges):
                key=(a+da,b+db)
                if key in active:
                    self.neighbor[key,ie]=lookup[active[key]^flip]
            for aa in range(a,a_max+1,2):
                for bb in range(b,b_max+1,2):
                    if (a,b)!=(aa,bb):
                        self.lower[(aa,bb),(a,b)]=lookup[active[aa,bb]]


def fiber(geom,q,p):
    E=geom.edges
    assert (len(E)+1)*p<2**31 and p>geom.a_max+geom.b_max
    max_r=min(geom.width*geom.height//2,(geom.a_max+geom.b_max)//2)
    pq=np.array([pow(q,r,p) for r in range(max_r+1)],dtype=np.int64)
    inv=np.array([0]+[pow(1-int(t),-1,p) for t in pq[1:]],dtype=np.int64)
    vec={(0,0):np.array([1,0],dtype=np.int32)}
    old={(0,0):np.tile(vec[0,0],(len(E)+1,1))}
    lam,elog={},{}
    for n in range(1,geom.a_max+geom.b_max+1):
        new={}
        for key in degrees(geom.a_max,geom.b_max,n):
            a,b=key
            states=geom.active[key]
            g=states.size
            pref=np.zeros((len(E)+1,g+1),dtype=np.int32)
            for ie,(_,_,da,db) in enumerate(E):
                if a>=da and b>=db:
                    np.add(pref[ie,:g],old[a-da,b-db][ie,geom.neighbor[key,ie]],out=pref[ie+1,:g])
                else:
                    pref[ie+1,:g]=pref[ie,:g]
            # General finite-field eigenvector with v_empty fixed to one.
            acc=pref[-1,:g]%p
            val=int(acc[0]) if g and states[0]==0 else 0
            rhs=pq[geom.r[key]]*acc
            elogval=n*val
            for (u,v),coeff in lam.items():
                if coeff and u<=a and v<=b:
                    oldkey=(a-u,b-v)
                    rhs-=np.int64(coeff)*vec[oldkey][geom.lower[key,oldkey]].astype(np.int64)
                    elogval-=coeff*elog[oldkey]
            if val:
                assert a%2==0 and b%2==0
                lam[key]=val
            elog[key]=elogval%p
            v=np.zeros(g+1,dtype=np.int32)
            v[:g]=((rhs%p)*inv[geom.r[key]])%p
            vec[key]=v
            np.add(pref,v,out=pref)
            np.remainder(pref,p,out=pref)
            new[key]=pref
        old=new
    return elog[geom.a_max,geom.b_max]*pow(geom.a_max+geom.b_max,-1,p)%p


def run(j,k,points):
    total=[0]*len(points)
    boxes=[]
    for da,db in [(1,1),(0,1),(1,0),(0,0)]:
        w,h=j+1-da,k+1-db
        if w<=0 or h<=0 or (w==1 and j) or (h==1 and k):
            continue
        start=perf_counter()
        geom=Geometry(w,h,2*j,2*k)
        size=sum(x.nbytes for table in [geom.active,geom.r,geom.neighbor,geom.lower] for x in table.values())
        print(f"geometry {w}x{h} arrays {size/2**20:.2f} MiB in {perf_counter()-start:.2f}s",flush=True)
        vals=[]
        for i,(p,q) in enumerate(points):
            value=fiber(geom,q,p)
            total[i]=(total[i]+(-1)**(da+db)*value)%p
            vals.append(value)
        print(f"box finished {len(vals)} points in {perf_counter()-start:.2f}s",flush=True)
        boxes.append(dict(w=w,h=h,sign=(-1)**(da+db),values=vals))
        del geom
        gc.collect()
    return dict(j=j,k=k,points=points,values=total,boxes=boxes)


if __name__=="__main__":
    cmd=argparse.ArgumentParser()
    cmd.add_argument("--j",type=int,default=3)
    cmd.add_argument("--k",type=int,default=4)
    cmd.add_argument("--primes",type=int,nargs="+",default=[1000003])
    cmd.add_argument("--qs",type=int,nargs="+",default=[2,3,-2])
    cmd.add_argument("--out",type=Path)
    opts=cmd.parse_args()
    points=[(p,q%p) for p in opts.primes for q in opts.qs]
    result=run(opts.j,opts.k,points)
    print(result["values"],flush=True)
    if opts.out:
        opts.out.write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
