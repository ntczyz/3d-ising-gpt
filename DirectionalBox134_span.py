"""Exact directional c444 via first arrival at span four (companion to DirectionalBox134).

For every interior plane crossed by a connected even-subgraph logarithm, at
least two marked bonds cross it. At longitudinal order eight and span four
all four cuts are therefore multilinear in their two-bond variables.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
import numpy as np
from DirectionalBox134 import directional_boxes, log_unit


def pmul(u,v):
    out=Counter()
    for (a,b),x in u.items():
        for (i,j),y in v.items():
            if a+i<=8 and b+j<=8:
                out[a+i,b+j]+=x*y
    return out


def run(a,b):
    n=a*b
    # Independent edge bits for horizontal and vertical edges of one layer.
    H=lambda r,c: 1 << (r*(b-1)+c)
    V=lambda r,c: 1 << (r*b+c)
    hcycles=np.zeros(1,dtype=np.int32)
    vcycles=hcycles.copy()
    for r,c in product(range(a-1),range(b-1)):
        hcycles=np.concatenate((hcycles,hcycles^(H(r,c)|H(r+1,c))))
        vcycles=np.concatenate((vcycles,vcycles^(V(r,c)|V(r,c+1))))
    # A tree path to vertex (r,c) along the left column and then along row r.
    paths=[(sum(H(r,j) for j in range(c)),sum(V(i,0) for i in range(r)))
           for r,c in product(range(a),range(b))]
    bits=max(a*(b-1),(a-1)*b)
    pop=np.fromiter((i.bit_count() for i in range(1<<bits)),dtype='int32')
    reflect=[tuple((a-1-r if dr else r)*b+(b-1-c if dc else c)
                   for r,c in product(range(a),range(b))) for dr,dc in product(range(2),repeat=2)]

    @lru_cache(None)
    def orbit(s):
        vertices=[i for i in range(n) if s>>i&1]
        return min(sum(1<<p[i] for i in vertices) for p in reflect)

    @lru_cache(None)
    def planar(canonical):
        # Every boundary has one tree representative and one affine copy
        # of the cycle space (generated independently by the elementary faces).
        h=v=0
        for i,(hi,vi) in enumerate(paths):
            if canonical>>i&1:
                h^=hi
                v^=vi
        counts=np.bincount(pop[hcycles^h]*(bits+1)+pop[vcycles^v],
                           minlength=(bits+1)**2).reshape(bits+1,bits+1)
        return {(i,j):int(counts[i,j]) for i,j in zip(*counts[:9,:9].nonzero())}

    groups=defaultdict(list)
    for i,j in combinations(range(n),2):
        s=(1<<i)|(1<<j)
        groups[orbit(s)].append(s)
    reps=sorted(groups)
    size=len(reps)
    kernel=defaultdict(lambda:np.zeros((size,size),dtype=np.uint64))
    start=np.zeros((size,9,9),dtype=np.uint64)
    for i,s in enumerate(reps):
        for (x,y),value in planar(s).items():
            start[i,x,y]=value
        for j,t in enumerate(reps):
            for key,count in Counter(orbit(s^u) for u in groups[t]).items():
                for deg,value in planar(key).items():
                    kernel[deg][i,j]+=np.uint64(count*value)
    plane=planar(0)
    inverse={(0,0):1}
    for x in range(9):
        for y in range(9):
            if x+y:
                inverse[x,y]=-sum(v*inverse[x-i,y-j] for (i,j),v in plane.items()
                                  if i+j and i<=x and j<=y)
    # Unnormalized contiguous cut-run of length l:
    # W(source) K^(l-1) W(source), then divide by plane^(l+1).
    powers=[]
    v=start.copy()
    denom_inv=inverse
    for l in range(1,5):
        sense=Counter()
        for i,s in enumerate(reps):
            right={(int(x),int(y)):int(v[i,x,y]) for x,y in zip(*v[i].nonzero())}
            for k,t in pmul(planar(s),right).items():
                sense[k]+=len(groups[s])*t
        denom_inv=pmul(denom_inv,inverse)
        powers.append(pmul(sense,denom_inv))
        if l<4:
            dest=np.zeros_like(v)
            for (i,j),matrix in kernel.items():
                data=np.ascontiguousarray(v[:,:9-i,:9-j]).reshape(size,-1)
                bound=(int(matrix.sum(axis=1).max())*int(data.max())+int(dest.max()))
                assert bound < (1<<64)
                dest[:,i:,j:] += (matrix@data).reshape(size,9-i,9-j)
            v=dest
    u,v,w,z=powers
    term=lambda f:f.get((8,8),0)
    # Ordinary log of the four-distinct-mark series, in nilpotent markers.
    return (term(z)-2*term(pmul(u,w))-term(pmul(v,v))
            +3*term(pmul(pmul(u,u),v))-term(pmul(pmul(u,u),pmul(u,u))))


if __name__=="__main__":
    # A=L4-L3 counts clusters with span <=3; B=L5-2L4+L3 has exact span 4.
    A={3:-1,4:1,5:0}
    B={3:1,4:-2,5:1}
    low=0
    dense_span={}
    for a in (3,4):
        for b in range(a,5):
            direct={c:log_unit(u)[4,4,4] for c,u in
                    directional_boxes(a,b,[3,4,5],(4,4,4)).items()}
            low+=(1 if a==b else 2)*A[a]*A[b]*(direct[4]-direct[3])
            dense_span[a,b]=direct[5]-2*direct[4]+direct[3]
    result=low
    print("all three spans <=3",low,flush=True)
    for a in (3,4,5):
        for b in range(a,6):
            val=run(a,b)
            if (a,b) in dense_span:
                assert val == dense_span[a,b]
            print("z span 4",a,b,val,flush=True)
            # The contribution of 3 AAB + 3 ABB + BBB with B assigned to z
            # can be symmetrized in x and y. Use the ordered-pair coefficient.
            pairs=[(a,b)] if a==b else [(a,b),(b,a)]
            result+=val*sum(3*A[i]*A[j]+3*A[i]*B[j]+B[i]*B[j] for i,j in pairs)
    print("directional bulk (4,4,4)",result,flush=True)
