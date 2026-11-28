"""One excess pair of edges in the genuine three-dimensional precision kernel."""
from itertools import combinations, product


def add(p,i,sign):
    return tuple(v+sign*(j==i) for j,v in enumerate(p))


def paths(goal,extra,bit):
    def walk(p,edges,seen,mask):
        distance=sum(abs(x-y) for x,y in zip(p,goal))
        if distance>edges or p==goal:
            if not edges and p==goal:
                yield mask
            return
        for i,sign in product(range(3),(-1,1)):
            q=add(p,i,sign)
            if q not in seen and sum(abs(x-y) for x,y in zip(q,goal))<edges:
                yield from walk(q,edges-1,seen|{q},mask|(0 if q==goal else bit[q]))
    origin=(0,0,0)
    return list(walk(origin,sum(goal)+extra,{origin},0))


def classify(goal):
    sites=list(product(*(range(-1,n+2) for n in goal)))
    bit={q:1<<i for i,q in enumerate(sites)}
    short=paths(goal,0,bit)
    long=paths(goal,2,bit)
    near=[]
    for p in short:
        # List one mask per vertex: multiple inter-arm contacts count separately.
        near.append([sum(bit.get(add(q,i,s),0) for i,s in product(range(3),(-1,1)))
                     for q in sites if p&bit[q]])
    dislong=[sum(1<<j for j,q in enumerate(long) if not p&q) for p in short]
    base=chords=detours=0
    for i,j in combinations(range(len(short)),2):
        a,b=short[i],short[j]
        if a&b: continue
        detours+=(dislong[i]&dislong[j]).bit_count()
        ab=sum((s&b).bit_count() for s in near[i])
        for k in range(j+1,len(short)):
            c=short[k]
            if (a|b)&c: continue
            base+=1
            chords+=ab+sum((s&c).bit_count() for s in near[i]+near[j])
    return base,detours,chords,-4*(detours-chords)


if __name__=='__main__':
    for v in [(1,1,1),(2,1,1),(2,2,1),(3,1,1),(2,2,2)]:
        print(v,*classify(v),flush=True)
