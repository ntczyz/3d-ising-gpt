import numpy as np

def moments(h,w,steps,p):
    a=h*w
    q=(p+1)//2
    states=np.arange(1<<a,dtype=np.int64)
    energy=np.zeros(1<<a,np.int64)
    for i,j in np.ndindex(h,w):
        k=w*i+j
        for l in ([k+1] if j+1<w else [])+([k+w] if i+1<h else []):
            energy+=((states>>k)^(states>>l))&1
    weights=np.array([pow(q,int(e),p) for e in energy])
    v=np.ones_like(states)
    s=[]
    for _ in range(steps):
        v=v*weights%p
        s.append(int(v.sum())%p)
        for k in range(a):
            v=(v+q*v[states^(1<<k)])%p
    return s

def degree(s,p):
    c=[1]; b=[1]; L=0; m=1; z=1
    for n in range(len(s)):
        d=sum(a*s[n-i] for i,a in enumerate(c) if i<=n)%p
        if not d:
            m+=1
            continue
        prev=c[:]
        scale=d*pow(z,-1,p)%p
        c.extend([0]*max(0,len(b)+m-len(c)))
        for i,t in enumerate(b): c[i+m]=(c[i+m]-scale*t)%p
        if 2*L<=n:
            L=n+1-L;b=prev;z=d;m=1
        else: m+=1
    return L

if __name__=='__main__':
    for h,w,n in [(3,3,51),(3,4,576),(2,6,560)]:
        s=moments(h,w,2*n,1009)
        print(h,w,degree(s,1009),s[:4],flush=True)

