"""Exact integer coefficient checks of the factorization by a spanning tree.
The variable counts disagreement weight. Parallel periodic bonds and loops stay.
"""
from collections import Counter, defaultdict
from itertools import product
from math import prod
from pathlib import Path
import json


def grid(shape):
    return product(*map(range,shape))


class Box:
    def __init__(self,shape):
        self.shape=shape
        self.coarse=[s//2 for s in shape]
        assert all(s%2==0 and s>=2 for s in shape)
        self.points=list(grid(shape))
        coarse={x:i for i,x in enumerate(grid(self.coarse))}
        lookup={x:i for i,x in enumerate(self.points)}
        self.n=len(self.points)
        self.g=len(coarse)
        self.ends=[]
        for x in self.points:
            a=coarse[tuple(i//2 for i in x)]
            b=coarse[tuple((i+1)//2%L for i,L in zip(x,self.coarse))]
            self.ends.append((a,b))
        # In 4^3 the incidence graph is K_8,8. Put both stars at 0 first.
        order=sorted(range(self.n),key=lambda v: 0 not in self.ends[v])
        parent=list(range(2*self.g))
        def root(k):
            while parent[k]!=k:
                k=parent[k]
            return k
        self.free=[]
        for v in order:
            a,b=self.ends[v]
            u,w=root(a),root(self.g+b)
            if u==w:
                self.free.append(v)
            else:
                parent[u]=w
        assert len(self.free)==self.n-2*self.g+1
        self.edges=[]
        self.groups=defaultdict(list)
        for v,x in enumerate(self.points):
            for i in range(3):
                y=list(x)
                y[i]=(y[i]+1)%shape[i]
                w=lookup[tuple(y)]
                # A bonds change A, even starts lie inside A and change B.
                h=1-x[i]%2
                assert self.ends[v][1-h]==self.ends[w][1-h]
                a,b=self.ends[v][h],self.ends[w][h]
                self.groups[h,a,i].append((v,w,b))
                self.edges.append((v,w,i,h,a,b))
        assert len(self.groups)==6*self.g
        assert all(len(l)==4 and len({b for v,w,b in l})==1 for l in self.groups.values())


def direct(box,weights):
    # Enumerate physical spins separately, with the first spin fixed.
    per_site=[0]*box.n
    width=0
    for (v,w,*_),c in zip(box.edges,weights):
        block=((1<<c)-1)<<width
        width+=c
        per_site[v]|=block
        per_site[w]|=block
    coeff=[0]*(width+1)
    coeff[0]=2
    delta=0
    for j in range(1,1<<(box.n-1)):
        delta ^= per_site[(j&-j).bit_length()]
        coeff[delta.bit_count()]+=2
    return coeff


def pair_masks(box,weights,side):
    incident=[0]*box.n
    coarse=[0]*box.g
    width=0
    for (v,w,_,h,a,b),c in zip(box.edges,weights):
        if h!=side:
            continue
        val=((1<<c)-1)<<width
        width+=c
        incident[v]^=val
        incident[w]^=val
        # Both xors are required when a=b. A loop stays in incident.
        coarse[a]^=val
        coarse[b]^=val
    masks=[0]
    for flip in coarse[1:]:
        masks.extend([x^flip for x in masks])
    return [incident[i] for i in box.free],masks


def paired(box,weights):
    f,A=pair_masks(box,weights,0)
    g,B=pair_masks(box,weights,1)
    coeff=[0]*(sum(weights)+1)
    u=v=0
    for j in range(1<<len(f)):
        if j:
            k=(j&-j).bit_length()-1
            u^=f[k]
            v^=g[k]
        # Popcounts implement the two coarse polynomials using all four
        # signed lifts. Each coarse spin has one global flip factored out.
        right=[(v^b).bit_count() for b in B]
        for a in A:
            d=(u^a).bit_count()
            for e in right:
                coeff[d+e]+=2
    return coeff


def compare(shape):
    box=Box(shape)
    row=dict(shape=shape,g=box.g,free_q=len(box.free),q_count=2**len(box.free),cases=[])
    uniform=[1]*len(box.edges)
    varied=[1+(j*j+3*j+2*i+v)%4 for j,(v,w,i,h,a,b) in enumerate(box.edges)]
    for name,weights in [('uniform',uniform),('varied',varied)]:
        a=direct(box,weights)
        b=paired(box,weights)
        assert a==b and sum(a)==2**box.n
        assert a==a[::-1] and a[0]==2
        row['cases'].append(dict(name=name,weights=weights,coefficients=a))
        print(shape,name,len(a),sum(v>0 for v in a),flush=True)
    return row


def inspect(box,pairs):
    vertices=[box.ends.index(e) for e in pairs]
    assert set(vertices)<=set(box.free)
    result=[]
    for side in (0,1):
        merged=Counter()
        changed=[]
        for (h,a,i),edges in sorted(box.groups.items()):
            if h!=side:
                continue
            b=edges[0][2]
            J=sum(-1 if (v in vertices)^(w in vertices) else 1 for v,w,_ in edges)
            if J!=4:
                changed.append([a,i,b,J])
            merged[min(a,b),max(a,b)]+=J
        z=Counter()
        for spins in range(1<<box.g):
            z[sum(J*(1-2*(((spins>>a)^(spins>>b))&1)) for (a,b),J in merged.items())]+=1
        result.append(dict(changed=changed,merged=[(a,b,j) for (a,b),j in sorted(merged.items())],
                           exponential_coefficients=dict(sorted(z.items()))))
    return dict(q_negative=pairs,physical_points=[box.points[v] for v in vertices],
                A=result[0],B=result[1])


def cubic():
    box=Box((4,4,4))
    zero=inspect(box,[])
    one=inspect(box,[(7,1)])
    for r in box.free:
        row=inspect(box,[box.ends[r]])
        for key in ['A','B']:
            assert len(row[key]['changed'])==3
            assert Counter(z[2] for z in row[key]['merged'])=={8:9,6:3}
            assert row[key]['exponential_coefficients']==one[key]['exponential_coefficients']
    p=inspect(box,[(7,1),(7,2)])
    q=inspect(box,[(7,1),(7,6)])
    assert p['A']['merged']==q['A']['merged']
    assert p['B']['exponential_coefficients']!=q['B']['exponential_coefficients']
    return dict(shape=box.shape,free_q=len(box.free),checked_single=len(box.free),
                examples=[zero,one,p,q])


if __name__=='__main__':
    result=dict(cubic=cubic(),checks=[compare(s) for s in
                     [(2,2,2),(4,2,2),(6,2,2)]])
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=1)+'\n')

