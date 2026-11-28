"""Test the full first nonminimal shell on actual finite replica graphs."""
from math import comb
from Seam66 import graph


def mixed_shell(width,height,depth,d,phase):
    from collections import deque
    adj = graph(width,height,depth,phase,d)
    layer = 2*width*height
    labels = [0]*(width*height)
    for i in range(width):
        for j in range(height):
            mult = 1+(-1)**j*({0:1,d:phase}.get(i,0))
            labels.extend([1 if i==0 else 2 if i==d else 0]*mult)
    labels *= depth
    def distances(src):
        queue = deque(src)
        dist = [len(adj)]*len(adj)
        for s in src:
            dist[s] = 0
        while queue:
            v = queue.popleft()
            for w in adj[v]:
                if dist[w]>dist[v]+1:
                    dist[w]=dist[v]+1
                    queue.append(w)
        return dist
    to_second = distances([i for i,s in enumerate(labels) if s==2])
    counts = [0,0,0]  # planar cycles, planar doubled chords, two verticals
    for root,tag in enumerate(labels):
        if tag != 1:
            continue
        path = [root]
        used = {root}
        to_root = distances([root])
        def visit(v, hit, vert):
            size = len(path)
            if size-1 + to_root[v]>4*d+2 or (not hit and size-1 + to_second[v]+2*d>4*d+2):
                return
            if size in (4*d,4*d+2) and hit and root in adj[v] and path[1]<v:
                vz = vert + (root//layer != v//layer)
                if size==4*d and vz==0:
                    counts[1] += sum(len(adj[x]&used)-2 for x in path)//2
                if size==4*d+2 and vz in (0,2):
                    counts[0 if vz==0 else 2] += 1
            if size==4*d+2:
                return
            for w in adj[v]:
                nv = vert+(v//layer != w//layer)
                if w in used or (labels[w]==1 and w<root) or nv>2:
                    continue
                used.add(w); path.append(w)
                visit(w,hit or labels[w]==2,nv)
                path.pop(); used.remove(w)
        visit(root,False,0)
    return counts


def bridge_count(d):
    # Enumerate relative-coordinate bridges; count allowed vertical insertions.
    from itertools import combinations
    total = 0
    for up in combinations(range(2*d),d):
        up = set(up)
        h = 0
        returns = []
        for i in range(2*d-1):
            h += 1 if i in up else -1
            if h == 0:
                returns.append(i+1)
        if returns:
            total += (2*returns[0]-1)*(4*d-2*returns[-1]-1)
        else:
            total += comb(4*d,2)
    return total


if __name__=='__main__':
    for d in range(1,10):
        assert bridge_count(d) == (12*d+2)*comb(2*d,d)-4*4**d
    for depth in (1,2):
        a,b = (mixed_shell(6,8,depth,2,phase) for phase in (1,-1))
        delta = [x-y for x,y in zip(a,b)]
        print(depth,a,b,delta,flush=True)
        assert delta[2] == (depth-1)*16*92
