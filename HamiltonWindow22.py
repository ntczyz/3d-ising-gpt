import random
from itertools import product

def make():
    m=3
    vert=list(product(range(m),repeat=3))
    def shift(p,d):
        q=list(p);q[d]=(q[d]+1)%m
        return vert.index(tuple(q))
    random.seed(62122)
    perms=[[shift(p,d) for p in vert] for d in range(3)]
    def cycles(perm):
        todo=set(range(27)); cs=[]
        while todo:
            i=min(todo); c=[]
            while i in todo:
                todo.remove(i);c.append(i);i=perm[i]
            cs.append(c)
        return cs
    for _ in range(50000):
        a,b=random.sample(range(3),2)
        inv={v:i for i,v in enumerate(perms[a])}
        pp=[inv[v] for v in perms[b]]
        group=random.choice(cycles(pp))
        for i in group:perms[a][i],perms[b][i]=perms[b][i],perms[a][i]
        cs=[cycles(p) for p in perms]
        if all(len(c)==1 for c in cs):return [c[0] for c in cs]
    raise RuntimeError('no decomposition')
if __name__=='__main__':
    c=make()
    print(c)
def window_poly(c,w):
    from collections import Counter
    coord={p:i for i,p in enumerate(w)}
    edges=[]
    gaps=[]
    for a in c:
        pos=sorted((a.index(p),coord[p]) for p in w)
        lengths=[]
        for (l,i),(r,j) in zip(pos,pos[1:]+pos[:1]):
            d=(r-l)%len(a) or len(a)
            lengths.append((i,j,d))
            edges.append((i,j,d))
        gaps.append(lengths)
    weights=Counter({(0,0):1})
    for i,j,d in edges:
        xor=(1<<i)^(1<<j)
        weights+=Counter({(b^xor,k+d):v for (b,k),v in weights.items()})
    return {k:v for (b,k),v in sorted(weights.items()) if not b},gaps

def main():
    import math
    c=make()
    t=math.tanh(.221654626)
    vals=[]
    for i in range(27):
        w=[c[0][(i+j)%27] for j in range(4)]
        p,g=window_poly(c,w)
        vals.append((sum(n*t**k for k,n in p.items())/(1+t**27)**3,i,w,g,p))
    for r,i,w,g,p in (min(vals),max(vals)):
        print(i,w,g,[(k,v) for k,v in p.items() if k<=14],r)
if __name__=='__main__':main()
if __name__=='__main__':
    c=make()
    assert len({(p,q) for a in c for p,q in zip(a,a[1:]+a[:1])})==81
    from itertools import accumulate
    a,b=[window_poly(c,c[0][i:i+4])[0] for i in (4,16)]
    residual=list(accumulate(accumulate(b.get(k,0)-a.get(k,0) for k in range(82))))
    assert residual[:3]==[0]*3 and min(residual[3:77])>0 and max(residual[77:])==0
