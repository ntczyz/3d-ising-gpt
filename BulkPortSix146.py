"""Rooted even horizontal edge multisets, exact longitudinal infinite spin moments."""
from collections import Counter
from fractions import Fraction as F
from itertools import product, permutations
from pathlib import Path
import json
from sympy import QQ, factor
from sympy.polys.fields import field


def rooted_classes(n):
    raw=set()
    def go(p,edges):
        if len(edges)==n:
            if p==(0,0):
                raw.add(tuple(sorted(edges)))
            return
        for a,b in ((1,0),(-1,0),(0,1),(0,-1)):
            q=(p[0]+a,p[1]+b)
            if abs(q[0])+abs(q[1])<=n-len(edges)-1:
                go(q,edges+[tuple(sorted((p,q)))])
    go((0,0),[])
    groups=Counter()
    for edges in sorted(raw):
        other=sorted(set(sum((list(e) for e in edges),[]))-{(0,0)})
        counts=Counter(edges)
        labels=[]
        for perm in permutations(range(1,len(other)+1)):
            ids=dict(zip(other,perm))
            ids[0,0]=0
            labels.append(tuple(sorted((min(ids[i],ids[j]),max(ids[i],ids[j]),m)
                                       for (i,j),m in counts.items())))
        groups[min(labels)]+=1
    return groups


def solve(edges,v):
    one=v**0
    zero=0*one
    root=(0,)*len(edges)
    cap=tuple(m for _,_,m in edges)
    keys=list(product(*(range(m+1) for m in cap)))
    half=[s for s in product((0,1),repeat=len(edges))]
    masks={}
    for k in keys:
        m=0
        for (i,j,_),e in zip(edges,k):
            if e%2: m^=(1<<i)|(1<<j)
        masks[k]=m
    diagonal=[{k:v**((m^odd).bit_count()) for k,m in masks.items()} for odd in (0,1)]
    splits={k:[(s,tuple(i-j for i,j in zip(k,s)))
               for s in keys if all(a<=b for a,b in zip(s,k))] for k in keys}
    steps={k:[j for s,j in splits[k] if s in half] for k in keys}
    def conv(x,y):
        return {k:sum((x[i]*y[j] for i,j in splits[k] if x[i] and y[j]),zero) for k in keys}
    r={root:one}
    lam={root:one}
    for k in keys[1:]:
        rhs=sum((diagonal[0][j]*r[j] for j in steps[k] if j!=k),zero)
        if masks[k]:
            rhs-=sum((lam[s]*r[j] for s,j in splits[k] if s!=k and s!=root and lam[s]),zero)
            r[k]=rhs/(one-diagonal[0][k]); lam[k]=zero
        else:
            r[k]=zero; lam[k]=rhs
    left={k:diagonal[0][k]*r[k] for k in keys}
    def overlap(x):
        return {k:(sum((left[i]*x[j] for i,j in splits[k] if left[i] and x[j]),zero)
                   if masks[k]==0 else zero) for k in keys}
    norm=overlap(r)
    def step(x,odd):
        d=diagonal[odd]
        return {k:sum((d[j]*x[j] for j in steps[k] if x[j]),zero) for k in keys}
    a=step(r,1)
    b=step(a,1)
    c=step(b,1)
    n1,n2,n3=map(overlap,[a,b,c])
    n4=overlap(step(step(a,0),1))
    lam2=conv(lam,lam)
    first=conv(n4,conv(norm,lam))
    second=conv(conv(n1,n1),lam2)
    third=conv(n2,n2); fourth=conv(n1,n3)
    den=conv(conv(norm,norm),conv(lam2,lam2))
    ans={}
    for k in keys:
        ans[k]=first[k]-second[k]+third[k]-fourth[k]
        ans[k]-=sum((den[s]*ans[j] for s,j in splits[k] if s!=root and den[s]),zero)
    return ans[cap]


def main():
    _,v=field("v",QQ)
    result={}
    for n in (2,4,6):
        groups=rooted_classes(n)
        total=0*v
        result[n]=[]
        print(n, len(groups),sum(groups.values()),flush=True)
        for edges,ct in sorted(groups.items()):
            h=solve(edges,v)
            for q in (F(1,3),F(1,2)):
                if h:
                    val=F(str(h.numer(QQ(q.numerator,q.denominator))))/F(str(h.denom(QQ(q.numerator,q.denominator))))
                else: val=F(0)
                assert solve(edges,q)==val
            hs=str(factor(h.as_expr()))
            result[n].append(dict(edges=edges,count=ct,coefficient=hs))
            total+=ct*h
            print(ct,edges,hs,flush=True)
        ans=str(factor(total.as_expr()))
        result[f"sum{n}"]=ans
        print("sum",n,ans,flush=True)
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')


if __name__=="__main__":
    main()
