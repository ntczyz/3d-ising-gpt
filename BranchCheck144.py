"""Finite-volume bridge jets from physical column histories and transverse moments."""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import prod
from pathlib import Path
import json


@dataclass(frozen=True)
class Block:
    axial: tuple
    leaves: tuple
    left: int
    right: int


def activity(v, changes, total):
    return ((v.denominator+v.numerator)**(total-changes)
            *(v.denominator-v.numerator)**changes)


def history_weights(b, height, periodic):
    """Sum a completely physical column tree conditional on its two port histories."""
    n=1<<height
    z=[[0]*n for _ in range(n)]
    def switches(s):
        count=((s^(s>>1)) & ((1<<(height-1))-1)).bit_count()
        return count + int(periodic and ((s&1)!=((s>>(height-1))&1)))
    single=[[activity(t,switches(s),height-1+int(periodic)) for s in range(n)] for t in b.axial]
    links=[[activity(t,d.bit_count(),height) for d in range(n)] for t in b.leaves]
    for root in range(n):
        factors=[[a[r]*l[root^r] for r in range(n)] for a,l in zip(single[1:],links)]
        for leaf in product(range(n),repeat=len(factors)):
            hs=(root,)+leaf
            w=single[0][root]*prod(f[x] for f,x in zip(factors,leaf))
            z[hs[b.left]][hs[b.right]]+=w
    return z


def raw_log(blocks,height,periodic):
    """Taylor-expand all 0, 1, 2 bridge powers before taking the formal log."""
    n=1<<height
    walls=[history_weights(b,height,periodic) for b in blocks]
    den=[sum(map(sum,z)) for z in walls]
    base=prod(den)
    dp={():list(map(sum,zip(*walls[0])))}
    e1=[height-2*s.bit_count() for s in range(n)]
    e=[[1]*n,e1,[(x*x-height)//2 for x in e1]]
    for z in walls[1:]:
        new={}
        for alpha,prior in dp.items():
            for k in range(3):
                end=[sum(x*e[k][a^b] for a,x in enumerate(prior)) for b in range(n)]
                new[alpha+(k,)]=[sum(v*row[c] for v,row in zip(end,z)) for c in range(n)]
        dp=new
    vals={k:F(sum(vec),base) for k,vec in dp.items()}
    zero=(0,)*(len(blocks)-1)
    assert vals[zero]==1
    assert all(not v for k,v in vals.items() if any(t%2 for t in k))
    logs={}
    for key in sorted(vals,key=sum)[1:]:
        degree=sum(key)
        correction=sum(sum(other)*v*vals[tuple(x-y for x,y in zip(key,other))]
                       for other,v in logs.items() if v and all(x>=y for x,y in zip(key,other)))
        logs[key]=vals[key]-F(correction,degree)
    return logs[(2,)*(len(blocks)-1)],den


def layer_moments(b,height,periodic):
    """Second calculation rotates the cut and sums the original layer spins."""
    n=1<<len(b.axial)
    local=[prod(activity(t,((s^(s>>(i+1)))&1),1) for i,t in enumerate(b.leaves)) for s in range(n)]
    vertical=[[prod(activity(t,((s^v)>>i)&1,1) for i,t in enumerate(b.axial)) for v in range(n)]
              for s in range(n)]
    @cache
    def raw(inserts):
        diagonal=[[w*(-1)**((s&mark).bit_count()) for s,w in enumerate(local)] for mark in inserts]
        def step(vec,d):
            return [w*sum(x*vertical[s][v] for s,x in enumerate(vec)) for v,w in enumerate(d)]
        if not periodic:
            vec=diagonal[0]
            for line in diagonal[1:]:vec=step(vec,line)
            return sum(vec)
        total=0
        for first in range(n):
            vec=[diagonal[0][first] if s==first else 0 for s in range(n)]
            for line in diagonal[1:]:vec=step(vec,line)
            total+=sum(w*vertical[s][first] for s,w in enumerate(vec))
        return total
    denom=raw((0,)*height)
    def expect(ports):
        marks=[0]*height
        for site,times in ports:
            for t in times:marks[t]^=1<<site
        return F(raw(tuple(marks)),denom)
    return denom,expect


def cov_contraction(blocks,height,periodic):
    pairs=list(combinations(range(height),2))
    norm=[]
    kernels=[]
    distance=[min(y-x,height-y+x) for x,y in pairs]
    for idx,block in enumerate(blocks):
        z,expect=layer_moments(block,height,periodic)
        norm.append(z)
        left=[expect([(block.left,p)]) for p in pairs]
        right=[expect([(block.right,p)]) for p in pairs]
        if idx==0:
            start=right
        elif idx==len(blocks)-1:
            final=left
        else:
            kernel=[[expect([(block.left,p),(block.right,q)])-l*r
                    for q,r in zip(pairs,right)] for p,l in zip(pairs,left)]
            kernels.append(kernel)
    v=final.copy()
    for k in reversed(kernels):
        v=[sum(a*b for a,b in zip(row,v)) for row in k]
    result=sum(a*b for a,b in zip(start,v))
    if periodic:
        classes=sorted(set(distance))
        sizes=[distance.count(d) for d in classes]
        # Fix the first interval's translation, sum all placements of the second.
        small=[final[distance.index(d)] for d in classes]
        for k in reversed(kernels):
            hist=[[sum(c for c,v in zip(row,distance) if v==e) for e in classes] for row in k]
            compressed=[hist[distance.index(d)] for d in classes]
            assert all(row==compressed[classes.index(d)] for row,d in zip(hist,distance))
            small=[sum(a*b for a,b in zip(row,small)) for row in compressed]
        short=sum(n*start[distance.index(d)]*b for n,d,b in zip(sizes,classes,small))
        assert short==result
    return result,norm


def bare_kernel_check():
    z,s,v=F(2,7),F(1,5),F(3,8)
    widths=range(1,13)
    for d in widths:
        for e in widths:
            direct=F(0)
            for h in range(-e,d+1):
                overlap=max(0,min(d,h+e)-max(0,h))
                direct+=v**(d+e-2*overlap)-v**(d+e)
            coeff=(1-v*v)*sum((d+e-2*r+1)*v**(d+e-2*r) for r in range(1,min(d,e)+1))
            assert direct==coeff
    # Sum the independent excess lengths i,j and the common core r>=1.
    geom=s*z/(1-s*z)
    x,y=v*z,v*s
    by_count=(1-v*v)*geom*(1/((1-x)*(1-y))+x/((1-x)**2*(1-y))+y/((1-x)*(1-y)**2))
    closed=(1-v*v)*z*s*(1-v*v*z*s)/((1-z*s)*(1-v*z)**2*(1-v*s)**2)
    assert by_count==closed
    return {"d_and_e_through":12,"v_z_s":list(map(str,(v,z,s))),"value":str(closed)}


def main():
    bare=Block((F(2,7),),(),0,0)
    ladder=Block((F(1,3),F(3,7)),(F(2,5),),0,0)
    fork=Block((F(2,5),F(1,4),F(3,8)),(F(1,3),F(2,7)),0,0)
    across=Block(ladder.axial,ladder.leaves,0,1)
    branches=Block(fork.axial,fork.leaves,1,2)
    cases=[(3,[bare,bare]),(4,[bare,ladder,fork]),(5,[ladder,fork,bare,ladder]),
           (4,[fork,bare,ladder,fork,bare]),(5,[bare,across,branches,across,fork]),
           (6,[ladder,across,branches,bare])]
    rows=[]
    for h,blocks in cases:
        for periodic in (False,True):
            raw,den=raw_log(blocks,h,periodic)
            pred,checkden=cov_contraction(blocks,h,periodic)
            assert raw==pred and den==checkden
            rows.append({"height":h,"bridges":len(blocks)-1,"periodic":periodic,
                         "blocks":[{"axial":list(map(str,b.axial)),"leaves":list(map(str,b.leaves)),
                                    "ports":[b.left,b.right]} for b in blocks],
                         "log_coefficient":str(raw),"per_layer":str(raw/h)})
            print(h,len(blocks)-1,periodic,float(raw/h),flush=True)
    out={"finite_checks":rows,"stationary_bare_kernel":bare_kernel_check()}
    Path(__file__).with_suffix(".json").write_text(json.dumps(out,indent=2)+"\n")


if __name__=="__main__":
    main()
