from itertools import product
from functools import cache

def mincut(nx,ny,nz):
    # Slice is the Young diagram with row lengths h.
    hs=[h for h in product(range(nz+1),repeat=ny)
        if all(a>=b for a,b in zip(h,h[1:]))]
    pop=list(map(sum,hs))
    scores=[sum(0<k<nz for k in h)+h[0]-h[-1] for h in hs]
    subsets=[[j for j,g in enumerate(hs) if all(b<=a for a,b in zip(h,g))] for h in hs]
    D=[{pop[i]:scores[i]} for i in range(len(hs))]
    for layer in range(1,nx):
        new=[{} for h in hs]
        for i,d in enumerate(D):
            for j in subsets[i]:
                inc=pop[j]; added=scores[j]+pop[i]-inc
                for k,e in d.items():
                    n=k+inc
                    if e+added<new[j].get(n,10**8): new[j][n]=e+added
        D=new
    return [min(d.get(k,10**8) for d in D) for k in range(nx*ny*nz+1)]

def low_polys(shape,p):
    from itertools import product
    from math import prod
    from operator import or_
    from functools import reduce
    nx,ny,nz=shape
    v=prod(shape)
    cuts=mincut(*shape)
    bound=max(n for n in range(v//2+1) if cuts[n]<=p)
    # More than half negative is impossible with positive exterior:
    # two ends of each occupied fiber cost >=2 in the extended graph.
    assert (v//2+1)*2*sum(1/d for d in shape)>p
    assert v%2 or cuts[v//2]>p
    nbs=[]
    for x,y,z in product(range(nx),range(ny),range(nz)):
        nbs.append(sum(1<<(a*ny*nz+b*nz+c) for a,b,c in
            [(x+1,y,z),(x-1,y,z),(x,y+1,z),(x,y-1,z),(x,y,z+1),(x,y,z-1)]
            if 0<=a<nx and 0<=b<ny and 0<=c<nz))
    u=(nx//2-1)*ny*nz+((ny-1)//2)*nz+(nz-1)//2
    marker=(1<<u)|(1<<(u+ny*nz))
    comps=[[],[]]
    for dims in product(*(range(1,d+1) for d in shape)):
        a,b,c=dims
        if sum(dims)>bound+2: continue
        projection_bound=2*sum(dims)-3-sum(bound//d for d,s in zip(shape,dims) if d==s)
        if projection_bound>p: continue
        coords=list(product(range(a),range(b),range(c)))
        faces=[sum(1<<i for i,co in enumerate(coords) if co[d]==h)
               for d in range(3) for h in [0,dims[d]-1]]
        steps=(b*c,c,1)
        ij=[co[0]*ny*nz+co[1]*nz+co[2] for co in coords]
        placements={}
        for pos in product(*(range(shape[i]-dims[i]+1) for i in range(3))):
            hits=tuple(j for j in range(6) if pos[j//2]==(shape[j//2]-dims[j//2] if j%2 else 0))
            placements.setdefault(hits,[]).append(pos[0]*ny*nz+pos[1]*nz+pos[2])
        for s in range(1,1<<len(coords)):
            k=s.bit_count()
            if k>bound or any(s&f==0 for f in faces): continue
            intern=sum((((s&~faces[2*j+1])<<step)&s).bit_count() for j,step in enumerate(steps))
            full=6*k-2*intern
            lost=[(s&f).bit_count() for f in faces]
            valid=[(full-sum(lost[j] for j in hit),ps) for hit,ps in placements.items()
                   if full-sum(lost[j] for j in hit)<=p]
            if not valid: continue
            reached=s&-s
            while True:
                old=reached
                for j,step in enumerate(steps):
                    reached|=s&(((reached&~faces[2*j])>>step)|((reached&~faces[2*j+1])<<step))
                if old==reached: break
            if reached!=s: continue
            local=sum(1<<ij[j] for j in range(len(coords)) if (s>>j)&1)
            for cost,ps in valid:
                for off in ps:
                    mask=local<<off
                    idxs=[ij[j]+off for j in range(len(coords)) if (s>>j)&1]
                    blocked=reduce(or_,(nbs[j] for j in idxs),mask)
                    comps[0].append((cost,k,mask,blocked))
                    if full<=p:
                        comps[1].append((full,k,mask,blocked))
    result=[]
    for wired,arr in enumerate(comps):
        arr.sort()
        z=[0]*(p+1); d=[0]*(p+1)
        def visit(start,energy,k,mask,forbid):
            z[energy]+=1
            d[energy]+=int((mask&marker).bit_count()==1)
            for i in range(start,len(arr)):
                e,size,chosen,blocked=arr[i]
                if energy+e>p: break
                if k+size<=bound and not chosen&forbid:
                    visit(i+1,energy+e,k+size,mask|chosen,forbid|blocked)
        visit(0,0,0,0,0)
        if not wired:
            z=[2*x for x in z]; d=[2*x for x in d]
        result.append((z,d))
    return result

if __name__=='__main__':
    from CubeLT130 import correlation_series,polys
    for shape,p in [((4,3,3),8),((4,4,3),10),((6,5,5),13)]:
        for w,(z,d) in enumerate(low_polys(shape,p)):
            if shape[0]==4: assert (z,d)==polys(*shape,w,p)
            print('shape',shape,'wired',w,'coeff',list(map(str,correlation_series(z,d,p))),'Z',z,'D',d,flush=True)

