"""Exact free-tube orbit counts and generic-order lower bounds by prime reduction."""
import numpy as np

def perm(x, w, swap, rev):
    cols = [(x >> (2*i)) & 3 for i in range(w)]
    if swap:
        cols = [((c & 1)<<1) + (c>>1) for c in cols]
    if rev:
        cols.reverse()
    return sum(c<<(2*i) for i,c in enumerate(cols))

def data(w, prime=1009):
    count=4**w
    def orbit(x):
        return {perm(x,w,s,r)^inv for s in (0,1) for r in (0,1)
                for inv in (0,count-1)}
    orbits=[orbit(x) for x in range(count)]
    reps=sorted({min(a) for a in orbits})
    if w==2:  # The square also permits a quarter-turn.
        def tr(x):
            return (x&9)+((x&2)<<1)+((x&4)>>1)
        reps=sorted({min(min(o),min(map(tr,o))) for o in orbits})
    d=len(reps)
    q=(prime+1)//2
    h=lambda x: sum(((x>>(2*i))^(x>>(2*i+1)))&1 for i in range(w))+((x^(x>>2))&((1<<(2*w-2))-1)).bit_count()
    dw=np.array([pow(q,h(x),prime) for x in range(count)],dtype=np.int64)
    u=np.ones(count,dtype=np.int64)
    seq=[]
    for _ in range(2*d-1):
        v=u*dw%prime
        seq.append(int(v.sum()%prime))
        for i in range(2*w):
            chunks=v.reshape(-1,2,1<<i)
            v=((chunks+q*chunks[:,::-1,:])%prime).reshape(-1)
        u=v
    H=np.array([seq[i:i+d] for i in range(d)],dtype=np.int64)
    rank=0; det=1
    for j in range(d):
        poss=np.flatnonzero(H[rank:,j])
        if not len(poss): continue
        i=rank+int(poss[0])
        if i!=rank:
            H[[rank,i]]=H[[i,rank]]
            det=-det
        v=int(H[rank,j]); det=det*v%prime
        mult=(H[rank+1:,j]*pow(v,-1,prime)%prime).reshape(-1,1)
        H[rank+1:]=(H[rank+1:]-mult*H[rank])%prime
        rank+=1
    return d,rank,(det if rank==d else 0),seq

if __name__=='__main__':
    for w in range(1,7):
        d,r,h,_=data(w)
        print('width, orbit count, Hankel rank, determinant modulo 1009:',w,d,r,h)
