from collections import Counter,defaultdict,deque
import os,sys,json
sys.path.insert(0,os.environ['TEMP']+'/ising-flint77')
from flint import fmpz_mat

def orbit_data():
    perm=[]
    for g in range(8):
        im=[0]
        for x in range(16):
            i,j=divmod(x,4)
            if g&1: i,j=j,i
            if g&2: i=3-i
            if g&4: j=3-j
            im += [v|(1<<(4*i+j)) for v in im]
        perm.append(im)
    can=[min(min(im[x],65535-im[x]) for im in perm) for x in range(65536)]
    reps=sorted(set(can))
    def energy(x):
        return ((x^(x>>1))&0x7777).bit_count()+((x^(x>>4))&4095).bit_count()
    return can,reps,energy

def find():
    can,reps,energy=orbit_data()
    adj={x:Counter(can[x^(1<<i)] for i in range(16)) for x in reps}
    groups=defaultdict(list)
    for x in reps: groups[energy(x)].append(x)
    modes=[]
    for e,cols in sorted(groups.items()):
        cset=set(cols)
        rows={x:set(adj[x])&cset for x in reps if x not in cset}
        inv=defaultdict(list)
        for x,inds in rows.items():
            for y in inds: inv[y].append(x)
        queue=deque(x for x in rows if len(rows[x])==1)
        while queue:
            x=queue.popleft()
            if len(rows[x])!=1: continue
            y=next(iter(rows[x]))
            cset.discard(y)
            for z in inv[y]:
                rows[z].discard(y)
                if len(rows[z])==1: queue.append(z)
        if not cset: continue
        c=sorted(cset)
        relevant=[x for x in reps if set(adj[x])&cset or x in cset]
        for k in range(0,17,2):
            mat=fmpz_mat([[adj[x][y]-(16-2*k)*int(x==y) for y in c] for x in relevant])
            ker,n=mat.nullspace()
            for j in range(n):
                from math import gcd
                v={y:int(ker[i,j]) for i,y in enumerate(c) if ker[i,j]}
                g=gcd(*v.values())
                v={y:a//g for y,a in v.items()}
                modes.append((e,k,v))
                print(e,k,len(v),flush=True)
    return modes
if __name__=='__main__':
    open('SquareModes115.json','w').write(json.dumps(find()))
