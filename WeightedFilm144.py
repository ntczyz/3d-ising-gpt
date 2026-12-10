"""Directed-x positive rational row certificates on actual finite-memory slab walks."""
from pathlib import Path
import json
from math import prod
from functools import cache
from fractions import Fraction as F
import numpy as np
from scipy.sparse import csr_matrix
from SlabWalk144 import advance,STEPS


@cache
def graph(width,memory):
    states = [(z,()) for z in range(width)]
    for _ in range(memory):
        states = [(z,h+(k,)) for z,h in states for k in advance(width,z,h)]
    lookup = {s:i for i,s in enumerate(states)}
    rows,cols,dirs = [],[],[]
    for i,(z,h) in enumerate(states):
        for k in advance(width,z,h):
            rows.append(i)
            cols.append(lookup[z+STEPS[h[0]][2],h[1:]+(k,)])
            dirs.append(k)
    return states,np.array(rows),np.array(cols),np.array(dirs)


def search(W,m,rho,save=False):
    p,q=rho.numerator,rho.denominator
    states,rows,cols,dirs=graph(W,m)
    factors=np.array([p*p,q*q,p*q,p*q,p*q,p*q],dtype=np.int64)
    M=csr_matrix((factors[dirs],(rows,cols)),shape=(len(states),len(states)))
    f=np.ones(len(states))
    for _ in range(140):
        f=M@f
        f/=f.max()
    scale=10000
    weights=np.maximum(1,np.ceil(10**7*f).astype(np.int64))
    def key(z,h):
        for d in h: z=6*z+d
        return z
    def canonical(z,h):
        return min(key(W-1-z if flipz else z,
                       tuple(k^(flipy if k in (2,3) else flipz if k in (4,5) else 0) for k in h))
                   for flipy in (0,1) for flipz in (0,1))
    if save:
        canonical_ids=[canonical(z,h) for z,h in states]
        reps={}
        for k,x in zip(canonical_ids,weights):
            reps[k]=min(reps.get(k,int(x)),int(x))
        weights=np.array([reps[i] for i in canonical_ids],dtype=np.int64)
    den=p*q*weights
    upper=int(max((scale*(M@weights)+den-1)//den))
    alpha=F(11,50)*F(upper,scale)
    print(W,m,rho,len(states),upper,float(alpha),flush=True)
    result=dict(width=W,memory=m,rho=str(rho),states=len(states),growth_numerator=upper,
                growth_denominator=scale,alpha=str(alpha),qmin=int(weights.min()),qmax=int(weights.max()))
    if save:
        dense=np.zeros(W*6**m,dtype=np.int64)
        for (z,h),x in zip(states,weights):
            key=z
            for k in h: key=6*key+k
            dense[key]=x
        Path(__file__).with_name(f"WeightedFilm144-w{W}m{m}.hex").write_text(
            "".join(f"{k:06x}{x:06x}" for k,x in sorted(reps.items())),encoding="ascii")
        # Include the exact total marked mass of prefixes of lengths <m and the weighted mth level.
        mass=[]
        for z in range(W):
            paths=[((),F(1))]
            sizes=[]
            for n in range(m):
                sizes.append(sum(w for h,w in paths))
                paths=[(h+(k,),w*F(int(factors[k]),p*q)) for h,w in paths for k in advance(W,z,h)]
            def idx(h):
                out=z
                for k in h: out=6*out+k
                return out
            initial=sum(w*int(dense[idx(h)]) for h,w in paths)/int(weights.min())
            t=F(11,50)
            c=sum(t**n*v for n,v in enumerate(sizes))+t**m*initial/(1-alpha)
            mass.append(c)
        result["rational_C"]=str(max(mass))
        result["C_ceiling"]=int(-(-max(mass).numerator//max(mass).denominator))
    return result


if __name__=="__main__":
    cases=[search(3,3,F(3,2),True),search(3,5,F(8,5),True),search(4,7,F(10,7),True)]
    Path(__file__).with_suffix(".json").write_text(json.dumps(cases,indent=2)+"\n",encoding="utf-8")
    print(cases)
