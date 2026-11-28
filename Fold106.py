"""Independent full cycle code versus mirror-fixed half-edge enumeration."""
from collections import Counter
from itertools import product


def graph(levels, cross):
    sites = list(product(range(levels),cross))
    edges = []
    for i,(x,(y,z)) in enumerate(sites):
        for w in [(x-1,(y,z)),(x,(y-1,z)),(x,(y,z-1))]:
            if w in sites:
                edges.append((sites.index(w),i))
    return sites,edges


def code(levels,cross,mirrors=False):
    sites,edges = graph(levels,cross)
    path = {0:0}
    tree = set()
    while len(path)<len(sites):
        for k,(i,j) in enumerate(edges):
            if (i in path) != (j in path):
                if j in path:
                    i,j = j,i
                path[j] = path[i] ^ (1<<k)
                tree.add(k)
    cycles = [path[i] ^ path[j] ^ (1<<k) for k,(i,j) in enumerate(edges) if k not in tree]
    source = path[sites.index((0,(0,0)))] ^ path[sites.index((levels-1,(0,0)))]
    if mirrors:
        tables = [(Counter(),Counter()) for _ in range(8)]
        maps = []
        lookup = {tuple(sorted(e)):i for i,e in enumerate(edges)}
        for j in range(8):
            p = [sites.index((levels-1-x,turn(t,j))) for x,t in sites]
            edge_map = [lookup[tuple(sorted((p[i],p[h])))] for i,h in edges]
            # Precompute byte images for an independent whole-graph symmetry test.
            maps.append([[perm(b,edge_map[i:i+8]) for b in range(256)]
                         for i in range(0,len(edges),8)])
    num,den = Counter(),Counter()
    current = 0
    for k in range(1<<len(cycles)):
        if k:
            current ^= cycles[(k&-k).bit_length()-1]
        den[current.bit_count()] += 1
        num[(current^source).bit_count()] += 1
        if mirrors:
            for part,word in enumerate((source^current,current)):
                chunks = word.to_bytes((len(edges)+7)//8,"little")
                for j,table in enumerate(maps):
                    if sum(t[b] for t,b in zip(table,chunks))==word:
                        tables[j][part][word.bit_count()] += 1
    if mirrors:
        return tables
    return num,den


def turn(p,j):
    y,z = p
    if j>=4:
        z = -z
    for _ in range(j%4):
        y,z = -z,y
    return y,z


def perm(bits,images):
    return sum(1<<i for k,i in enumerate(images) if bits>>k&1)


def folded(levels,cross):
    sites,edges = graph(levels//2,cross)
    source = 1<<sites.index((levels//2-1,(0,0)))
    seam = (1<<len(cross))-1
    tables = [(Counter(),Counter()) for _ in range(8)]
    square = []
    masks = []
    for j in range(8):
        p = [sites.index((x,turn(t,j))) for x,t in sites]
        edge_index = {tuple(sorted(e)):i for i,e in enumerate(edges)}
        square.append([edge_index[tuple(sorted((p[p[a]],p[p[b]])))] for a,b in edges])
        masks.append({v for v in range(seam+1) if perm(v,p[:len(cross)])==v})
    toggles = [(1<<i)|(1<<j) for i,j in edges]
    parity = current = 0
    for k in range(1<<len(edges)):
        if k:
            i = (k&-k).bit_length()-1
            parity ^= toggles[i]
            current ^= 1<<i
        for part,req in enumerate((source,0)):
            s = parity^req
            if s & ~seam:
                continue
            degree = 2*current.bit_count()+s.bit_count()
            for j in range(8):
                if s in masks[j] and perm(current,square[j])==current:
                    tables[j][part][degree] += 1
    return tables


def series(pair,order):
    num,den = pair
    assert den[0]==1
    a = []
    for i in range(order+1):
        a.append(num[i]-sum(v*a[i-j] for j,v in den.items() if 0<j<=i))
    return a


def vertex_fold(levels,cross):
    sites,all_edges = graph((levels+1)//2,cross)
    size = len(cross)
    centre = [e for e in all_edges if max(e)<size]
    half = [e for e in all_edges if max(e)>=size]
    source = 1<<sites.index(((levels-1)//2,(0,0)))
    mask = (1<<size)-1
    def image(edges,p):
        loc = {tuple(sorted(e)):i for i,e in enumerate(edges)}
        return [loc[tuple(sorted((p[a],p[b])))] for a,b in edges]
    def boundary(bits,edges):
        parity = 0
        for k,(a,b) in enumerate(edges):
            if bits>>k&1:
                parity ^= (1<<a)|(1<<b)
        return parity
    answer = []
    for j in range(8):
        p = [sites.index((x,turn(t,j))) for x,t in sites]
        q = image(centre,p)
        mids = Counter((boundary(b,centre),b.bit_count()) for b in range(1<<len(centre))
                       if perm(b,q)==b)
        square = image(half,[p[i] for i in p])
        row = (Counter(),Counter())
        for h in range(1<<len(half)):
            if perm(h,square)!=h:
                continue
            raw = boundary(h,half)
            for part,src in enumerate((source,0)):
                r = raw^src
                if r & ~mask:
                    continue
                target = r^perm(r,p[:size])
                for (ends,count),mult in mids.items():
                    if ends==target:
                        row[part][2*h.bit_count()+count] += mult
        answer.append(row)
    return answer


if __name__ == "__main__":
    for layers,shape in [(2,"square"),(3,"cross"),(4,"cross")]:
        cross = sorted((p for p in product(range(-1,2),repeat=2)
                        if shape=="square" or abs(p[0])+abs(p[1])<=1))
        order = 27
        c3 = series(code(layers,cross),order)
        c2 = series(code(layers,[p for p in cross if p[1]==0]),order)
        folding = folded if layers%2==0 else vertex_fold
        half = folding(layers,cross)
        assert code(layers,cross,mirrors=True)==half
        phi = [series(pair,order) for pair in half]
        trace = [v+2*c2[i]+5*(i==layers-1)+sum(row[i] for row in phi)
                 for i,v in enumerate(c3)]
        assert all(n%16==0 for n in trace)
        print(shape,"d",layers-1,"checked through",order,"first odd trace/16",
              next(((i,n//16) for i,n in enumerate(trace) if n%32),None))
