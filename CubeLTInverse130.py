"""Independent exact enumerator: start with coordinate-compressed ideals and undo
the three compressions. Each inverse move only increases the open cut cost."""
from itertools import product
from functools import cache
from CubeLTBounds130 import low_polys

def compressed(shape,p):
    nx,ny,nz=shape
    h=[a for a in product(range(nz+1),repeat=ny) if all(x>=y for x,y in zip(a,a[1:]))]
    n=[sum(a) for a in h]
    c=[sum(0<v<nz for v in a)+a[0]-a[-1] for a in h]
    masks=[sum(((1<<v)-1)<<(i*nz) for i,v in enumerate(a)) for a in h]
    su=[[j for j,b in enumerate(h) if all(y<=x for x,y in zip(a,b))] for a in h]
    def visit(u,m,e,t):
        if t==nx:
            if m.bit_count()<=nx*ny*nz//2: yield m,e
            return
        for j in su[u]:
            new=e+c[j]+n[u]-n[j]
            if new<=p: yield from visit(j,m|(masks[j]<<(ny*nz*t)),new,t+1)
    for i in range(len(h)):
        if c[i]<=p: yield from visit(i,masks[i],c[i],1)

def decompress(shape,p):
    nx,ny,nz=shape
    coords=list(product(*map(range,shape)))
    @cache
    def scatter(axis,f,line):
        return sum(((line>>i)&1)<<j for i,j in enumerate(fibers[axis][f]))
    fibers=[]
    neighbors=[]
    for d in range(3):
        keys=[k for k in coords if k[d]==0]
        ff=[[j for j,c in enumerate(coords) if all(c[i]==k[i] for i in range(3) if i!=d)] for k in keys]
        aa=[[(i,k) for i,key in enumerate(keys[:j]) for k in range(3) if key[k]+1==pos[k] and
             all(key[t]==pos[t] for t in range(3) if t!=k)] for j,pos in enumerate(keys)]
        fibers.append(ff); neighbors.append(aa)
    sites=[sum(1<<j for j in line) for line in fibers[2]]
    marker=(1<<coords.index((nx//2-1,ny//2,nz//2))) | (1<<coords.index((nx//2,ny//2,nz//2)))
    rim=[sum(1<<j for j,x in enumerate(coords) if x[d]==k) for d in range(3) for k in [0,shape[d]-1]]
    sums=[([0]*(p+1),[0]*(p+1)) for _ in range(2)]
    def out(mask,e):
        total=mask.bit_count(); multiplicity=1 if total*2==len(coords) else 2
        wrong=(mask&marker).bit_count()==1
        sums[0][0][e]+=multiplicity; sums[0][1][e]+=multiplicity*wrong
        R=sum((mask&face).bit_count() for face in rim)
        totalrim=sum(face.bit_count() for face in rim)
        for er in [R]+([totalrim-R] if multiplicity==2 else []):
            if e+er<=p:
                sums[1][0][e+er]+=1; sums[1][1][e+er]+=wrong
    @cache
    def options(n,k):
        return [(s,((s^(s>>1))&((1<<(n-1))-1)).bit_count()-int(0<k<n))
                for s in range(1<<n) if s.bit_count()==k]
    @cache
    def plan(d,counts):
        # For count=0 adjacent choices contribute zero excess on every move.
        order=[i for i,a in enumerate(counts) if a]
        return [(i,options(shape[d],counts[i]),
                 [(j,k,abs(counts[i]-counts[j])) for j,k in neighbors[d][i] if counts[j]])
                for i in order]
    def unroll(d,m,e):
        if d<0: out(m,e); return
        counts=tuple((m&scatter(d,f,(1<<shape[d])-1)).bit_count() for f in range(len(fibers[d])))
        layers=plan(d,counts)
        chosen={}
        def step(j,a,cut):
            if j==len(layers): unroll(d-1,a,cut); return
            f,opts,links=layers[j]
            for word,extra in opts:
                ret=cut+extra
                for g,k,minimum in links:
                    v=chosen[g]
                    if k<d and word&~v: ret=p+1; break
                    ret+=(v^word).bit_count()-minimum
                if ret<=p:
                    chosen[f]=word
                    step(j+1,a|scatter(d,f,word),ret)
        step(0,0,e)
    for m,e in compressed(shape,p): unroll(2,m,e)
    return sums

if __name__=='__main__':
    shape=(6,5,5); p=13
    ans=decompress(shape,p)
    assert ans==low_polys(shape,p)
    print(ans)
