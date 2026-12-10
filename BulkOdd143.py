"""Full first root-of-unity pole including all translated-tree interferences.
Compact edge bitboards for genuine embedded square-grid trees. No shape matching
up to rotations. All amplitudes are evaluated exactly modulo cyclotomic Phi_r.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
import time
import sys
import sympy as sy
from sympy.polys.domains import QQ

B=16
S=B*B
MASK=(1<<S)-1
FIRSTCOL=sum(1<<(B*i) for i in range(B))
FIRSTROW=(1<<B)-1
START=1<<(B+1)

def split(tree):return tree&MASK,tree>>S

def occupied(h,v):return h|(h<<1)|v|(v<<B)

def internal(h,v):
    x=h<<1;y=v<<B
    return ((h&x)&(v|y)) | ((v&y)&(h|x))

def grow(trees):
    out=set()
    add=out.add
    for tree in trees:
        h,v=split(tree);w=occupied(h,v)
        leaves=w^internal(h,v)
        while leaves:
            a=leaves&-leaves;leaves^=a
            opts=[]
            if not (w & (a<<1)): opts.append((a<<1,a,0))
            if not (w & (a>>1)): opts.append((a>>1,a>>1,0))
            if not (w & (a<<B)): opts.append((a<<B,0,a))
            if not (w & (a>>B)): opts.append((a>>B,0,a>>B))
            for (b,e,g),(c,f,j) in combinations(opts,2):
                new=b|c
                shift=(1 if new&FIRSTCOL else 0)+(B if new&FIRSTROW else 0)
                add(((h|e|f)|((v|g|j)<<S))<<shift)
    return out

def profile(h,v,r):
    I=internal(h,v)
    def visit(a,parent):
        n=1
        for b,mask in ((a<<1,h&a),(a>>1,(h<<1)&a),(a<<B,v&a),(a>>B,(v<<B)&a)):
            if mask and b&I and b!=parent:
                j=visit(b,a)
                sizes.append(min(j,r-1-j)); n+=j
        return n
    sizes=[]
    count=visit(I&-I,0)
    assert count==r-1
    return tuple(sorted(sizes))

def partition_amplitudes(reps,r):
    """Independent Boolean-lattice DP for the ordered partitions (A.4) at 2521.
    For each mask store its partial subset zeta transforms with the first j
    bits free. Then all proper submasks are summed in O(m) operations per mask.
    Only used when --ordered is present. Numba compiles this integer loop.
    """
    import numpy as np
    from numba import njit
    if not hasattr(partition_amplitudes,'kernel'):
        @njit
        def kernel(edges,weights):
            m=len(edges);N=1<<m;p=2521
            boundary=np.zeros(N,dtype=np.int32)
            partial=np.zeros((N,m),dtype=np.int16)
            for j in range(m):partial[0,j]=1
            for mask in range(1,N):
                rhs=0; first=-1
                for j in range(m):
                    if mask&(1<<j):
                        rhs+=partial[mask^(1<<j),j]
                        if first<0:first=j
                if mask==N-1:return rhs%p
                source=boundary[mask^(1<<first)]^edges[first]
                boundary[mask]=source;h=0
                while source:
                    h+=1;source &= source-1
                acc=(rhs*weights[h//2])%p
                for j in range(m):
                    partial[mask,j]=acc
                    if mask&(1<<j):
                        acc+=partial[mask^(1<<j),j]
                        if acc>=p:acc-=p
            return -1
        partition_amplitudes.kernel=kernel
    prime=2521;z=pow(17,2520//r,prime)
    weights=np.array([0]+[pow(z,j,prime)*pow(1-pow(z,j,prime),-1,prime)%prime for j in range(1,r)],dtype=np.int64)
    result=[]
    for tree in reps:
        h,v=split(tree);edges=[]
        for bits,d in [(h,1),(v,B)]:
            while bits:
                site=bits&-bits;bits^=site
                pos=site.bit_length()-1;edges.append((pos,pos+d))
        nodes=sorted(set(x for e in edges for x in e));ids={x:i for i,x in enumerate(nodes)}
        masks=np.array([(1<<ids[x])|(1<<ids[y]) for x,y in edges],dtype=np.int32)
        result.append(int(partition_amplitudes.kernel(masks,weights)))
    return z,result

def analyze(trees,r,ordered=False):
    groups={};profiles={};keys=[];reps=[]
    for t in trees:
        h,v=split(t); w=occupied(h,v); shape=profile(h,v,r)
        code=profiles.get(shape,-1)
        if code<0:
            code=len(keys);keys.append(shape);profiles[shape]=code;reps.append(t)
        prev=groups.get(w)
        if prev is None: groups[w]=code
        elif isinstance(prev,int): groups[w]=[prev,code]
        else: prev.append(code)
    diagonal=Counter();cross=Counter();multiplicity=Counter()
    for item in groups.values():
        if isinstance(item,int):
            diagonal[item]+=1;multiplicity[1]+=1
        else:
            multiplicity[len(item)]+=1
            for i in item:diagonal[i]+=1
            for i,j in combinations(item,2):cross[tuple(sorted((i,j)))]+=2
    # Exact cyclotomic arithmetic via polynomials over QQ, reduced at every step.
    x=sy.symbols('x')
    cyclo=sy.Poly(sy.cyclotomic_poly(r,x),x,domain=QQ)
    one=sy.Poly(1,x,domain=QQ)
    def poly(v):return sy.Poly(v,x,domain=QQ)
    scale=(poly((-2)**(r-1))*poly((1-x)**2).invert(cyclo)).rem(cyclo)
    factors={b:poly((1-x**(b+1))*(1-x**((-b)%r))).invert(cyclo) for b in range(1,r-1)}
    amp=[]
    for key in keys:
        a=scale
        for b in key:a=(a*factors[b]).rem(cyclo)
        # Under conjugation a is real. Verify this in the field.
        conj=sum(c*x**((-m[0])%r) for m,c in a.terms())
        assert poly(conj).rem(cyclo)==a
        amp.append(a)
    diag=sum((n*amp[i]**2 for i,n in diagonal.items()),0*one).rem(cyclo)
    off=sum((n*amp[i]*amp[j] for (i,j),n in cross.items()),0*one).rem(cyclo)
    def serial(a):return [str(a.nth(j)) for j in range(cyclo.degree())]
    zreal=(poly(x)+poly(x**(r-1))).rem(cyclo)
    realdegree=max(1,cyclo.degree()//2)
    columns=sy.Matrix([[((zreal**j).rem(cyclo)).nth(i) for j in range(realdegree)]
                       for i in range(cyclo.degree())])
    def real_serial(a):
        result=columns.gauss_jordan_solve(sy.Matrix([a.nth(i) for i in range(cyclo.degree())]))[0]
        return list(map(str,result))
    if r==5:assert real_serial(diag+off)==['106496/625','7168/625'] and real_serial(off)==['4096/625','0']
    extra={}
    if ordered:
        root,computed=partition_amplitudes(reps,r)
        assert sy.isprime(2521) and sy.n_order(root,2521)==r
        def val_mod(pol):
            coeffs=[sy.Rational(pol.nth(i)) for i in range(cyclo.degree())]
            return sum(int(c.p)*pow(int(c.q),-1,2521)*root**i for i,c in enumerate(coeffs))%2521
        assert [val_mod(a) for a in amp]==computed
        extra={'independent_ordered_partitions_root_mod_2521':root,
               'independent_ordered_partitions_by_cut_profile_mod_2521':
                 {','.join(map(str,k)):v for k,v in zip(keys,computed)}}
    return {**extra,'r':r,'trees':len(trees),'supports':len(groups),
            'support_multiplicities':dict(sorted(multiplicity.items())),
            'sum_support_sizes_squared':sum(n*j*j for j,n in multiplicity.items()),
            'cyclotomic':str(cyclo.as_expr()),'diag':serial(diag),'interference':serial(off),
            'full':serial(diag+off),'real_full':real_serial(diag+off),'real_interference':real_serial(off),
            'profile_counts':{','.join(map(str,keys[i])):v for i,v in diagonal.items()},
            'cross_counts_ordered':{';'.join(sorted([','.join(map(str,keys[i])),','.join(map(str,keys[j]))])):c
                           for (i,j),c in cross.items()}}
def main():
    upper=int(sys.argv[1]) if len(sys.argv)>1 else 10
    if not 2<=upper<=10: raise ValueError('bitboard certified for r=2,...,10')
    base=Path(__file__).resolve();output=base.with_suffix('.json')
    data=json.loads(output.read_text(encoding='utf-8')) if output.exists() else {}
    trees={START,START<<S}; start=time.monotonic()
    for r in range(2,upper+1):
        trees=grow(trees)
        row=analyze(trees,r,ordered="--ordered" in sys.argv)
        if r<=5:assert row['trees']==[4,18,76,372][r-2] and row['supports']==[4,18,76,364][r-2]
        data[str(r)]=row
        temp=output.with_suffix('.partial');temp.write_text(json.dumps(data,indent=2)+'\n',encoding='utf-8');temp.replace(output)
        print(r,row['trees'],row['supports'],row['full'],round(time.monotonic()-start,2),flush=True)
if __name__=='__main__':main()
