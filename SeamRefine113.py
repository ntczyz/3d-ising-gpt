"""Exact one-spin recoloring for free rectangular cross sections."""
import numpy as np

def run(h,w):
    A=h*w
    n=1<<(A-1)
    mask=2*n-1
    sites=np.arange(n,dtype=np.int32)
    colors=np.zeros(n,dtype=np.int32)
    for i in range(h):
        for j in range(w):
            p=i*w+j
            for other in ([p+1] if j+1<w else [])+([p+w] if i+1<h else []):
                colors+=((sites>>p)^(sites>>other))&1
    history=[len(np.unique(colors))]
    while True:
        adj=np.empty((n,A+1),np.int32)
        for p in range(A):
            v=sites^(1<<p)
            adj[:,p+1]=colors[np.minimum(v,mask^v)]
        adj[:,1:].sort(axis=1)
        adj[:,0]=colors
        _,colors=np.unique(adj,axis=0,return_inverse=True)
        colors=colors.reshape(-1).astype(np.int32)
        count=int(colors.max())+1
        if count==history[-1]:
            break
        history.append(count)
    # Burnside for spatial symmetries and global reversal.
    total=order=0
    for tr in range(1+(h==w)):
        for flip_i in range(2):
            for flip_j in range(2):
                perm=[]
                for i,j in np.ndindex(h,w):
                    a,b=(j,i) if tr else (i,j)
                    perm.append((h-1-a if flip_i else a)*w+(w-1-b if flip_j else b))
                seen=set()
                cycles=[]
                for i in range(A):
                    if i in seen: continue
                    k=0
                    while i not in seen:
                        seen.add(i); i=perm[i]; k+=1
                    cycles.append(k)
                total+=(1<<len(cycles))*(1+int(all(k%2==0 for k in cycles)))
                order+=2
    assert total%order==0
    print(h,w,history,total//order,flush=True)

if __name__=='__main__':
    for h,w in [(2,w) for w in range(2,11)]+[(3,3),(3,4),(3,5),(3,6),(4,4)]:
        run(h,w)
