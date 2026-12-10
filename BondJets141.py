"""Resolve the pressure by the multiplicities of individual transverse bonds."""
import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import product
import json
from pathlib import Path
import networkx as nx
from gmpy2 import mpq
import sympy as sy


def shapes(h):
    steps=((1,0),(-1,0),(0,1),(0,-1))
    out=set()
    def walk(u,edges,left):
        if not left:
            x=min(v[0] for e in edges for v in e)
            y=min(v[1] for e in edges for v in e)
            out.add(tuple(sorted(tuple(sorted((v[0]-x,v[1]-y) for v in e)) for e in edges)))
            return
        for dx,dy in steps:
            v=(u[0]+dx,u[1]+dy)
            if abs(v[0])+abs(v[1])<left:
                walk(v,edges+[(u,v)],left-1)
    walk((0,0),[],h)
    return sorted(out)


def group(embeddings):
    classes=defaultdict(list)
    same_weight=nx.algorithms.isomorphism.categorical_edge_match("weight",0)
    for shape in embeddings:
        graph=nx.Graph()
        for (a,b),m in Counter(shape).items():
            graph.add_edge(a,b,weight=m)
        signature=tuple(sorted(tuple(sorted(e["weight"] for e in graph[v].values())) for v in graph))
        for rep,members in classes[signature]:
            if nx.is_isomorphic(graph,rep,edge_match=same_weight):
                members.append(shape)
                break
        else:
            classes[signature].append((graph,[shape]))
    return [members for gs in classes.values() for _,members in gs]


def local_solver(shape):
    counts=Counter(shape)
    points=sorted({p for e in counts for p in e})
    keys=sorted(counts)
    masks=[(1<<points.index(a)) | (1<<points.index(b)) for a,b in keys]
    target=tuple(counts[e] for e in keys)
    indices=sorted(product(*(range(m+1) for m in target)),key=sum)
    pos={a:i for i,a in enumerate(indices)}
    grading=list(map(sum,indices))
    ks=[]
    for a in indices:
        pat=0
        for edge,n in zip(masks,a):
            if n%2:
                pat^=edge
        ks.append(pat.bit_count()//2)
    clear=[i for i,k in enumerate(ks) if k==0 and i>0]
    neighbors=[[]]
    cuts=[[]]
    for i,a in enumerate(indices[1:],1):
        neighbors.append([pos[tuple(x-y for x,y in zip(a,b))] for b in
                          product(*(range(1+min(1,m)) for m in a)) if any(b)])
        cuts.append([(j,pos[tuple(x-y for x,y in zip(a,indices[j]))])
                     for j in clear if j<i and grading[j]<grading[i] and
                     all(y<=x for x,y in zip(a,indices[j]))])
    def evaluate(u):
        f=[mpq(0)]*len(indices)
        lam=f.copy()
        dlog=f.copy()
        f[0]=lam[0]=1
        for i in range(1,len(indices)):
            w=u**ks[i]
            s=sum(f[j] for j in neighbors[i])
            if ks[i]:
                f[i]=(w*s-sum(lam[j]*f[k] for j,k in cuts[i]))/(1-w)
            else:
                lam[i]=s
                dlog[i]=grading[i]*s-sum(dlog[j]*lam[k] for j,k in cuts[i])
        return dlog[-1]/grading[-1]
    return evaluate


@cache
def denominator(h):
    z=sy.symbols("z")
    d=sy.Poly(sy.prod(sy.cyclotomic_poly(k,z-1)**(h-2*k+1)
                      for k in range(1,h//2+1)),z)
    return [int(d.nth(i)) for i in range(d.degree()+1)]


def jets(shape):
    h=len(shape)
    denom=denominator(h)
    evaluate=local_solver(shape)
    def val(poly,x):
        acc=0
        for c in reversed(poly):
            acc=acc*x+c
        return acc
    row=[evaluate(mpq(u))*val(denom,u+1) for u in range(2,len(denom)+4)]
    coeff=[mpq(0)]*len(denom)
    basis=[mpq(1)]
    for i in range(len(denom)):
        for j,b in enumerate(basis):
            coeff[j]+=row[0]*b
        basis=[((basis[j-1] if j else 0)-(i+3)*(basis[j] if j<len(basis) else 0))/(i+1)
               for j in range(len(basis)+1)]
        row=[y-x for x,y in zip(row,row[1:])]
    assert all(x==0 for x in row), "denominator/degree consistency check"
    p=next(i for i,v in enumerate(denom) if v)
    pole=[]
    for i in range(p):
        pole.append((coeff[i]-sum(denom[p+j]*pole[i-j] for j in range(1,i+1)
                                   if p+j<len(denom)))/denom[p])
    return list(reversed(pole))   # z^-1 first


def main(h):
    grouped=group(shapes(h))
    records=[]
    total=Counter()
    for members in grouped:
        poles=jets(members[0])
        # For n>0, [u^n](1+u)^(-j) = (-1)^n binom(n+j-1,j-1).
        # The constant term of that polynomial is 1 for every j.
        alt=sum(poles)
        if not any(poles):
            continue
        axes=Counter(sum(a[1]==b[1] for a,b in shape) for shape in members)
        for n,count in axes.items():
            total[n]+=alt*count
        records.append(dict(example=members[0], emb=len(members), directions=axes,
                            laurent=list(map(str,poles)), alternating_constant=str(alt)))
    data=dict(degree=h,embeddings=sum(map(len,grouped)),graph_types=len(grouped),
              resonant_classes=records,alternating_by_direction={i:str(v) for i,v in sorted(total.items())})
    ranks=defaultdict(lambda: [0,mpq(0)])
    for record in records:
        bonds=set(record["example"])
        vertices={p for e in bonds for p in e}
        rank=len(bonds)-len(vertices)+1
        c=mpq(record["alternating_constant"])
        ranks[rank][0]+=int(c!=0)
        ranks[rank][1]+=record["emb"]*c
    data["by_number_of_independent_cycles"]={
        rank:dict(nonzero_classes=n,contribution=str(c)) for rank,(n,c) in sorted(ranks.items())}
    dest=Path(__file__).with_name("BondJets141-degree"+str(h)+".json")
    dest.write_text(json.dumps(data,indent=2)+"\n")
    print(h,data["embeddings"],len(grouped),len(records),data["alternating_by_direction"],flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("h",type=int,choices=[6,8,10])
    main(p.parse_args().h)
