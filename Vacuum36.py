"""Truncated even-graph expansion for 2 by W by n free boxes."""
from collections import defaultdict
from Bands34 import edges, counts

def box(w,n,d=8):
    tab={(0,0):1}
    for layer in range(n):
        for a,b in edges(w):
            h=(1<<a)|(1<<b)
            new=defaultdict(int,tab)
            for (s,k),v in tab.items():
                if k<d: new[s^h,k+1]+=v
            tab=new
        if layer<n-1:
            tab={(s,k+s.bit_count()):v for (s,k),v in tab.items() if k+s.bit_count()<=d}
    return [tab.get((0,k),0) for k in range(d+1)]

def mul(a,b):
    return [sum(a[j]*b[k-j] for j in range(k+1)) for k in range(len(a))]
def div(a,b):
    assert b[0]==1
    q=[]
    for k,v in enumerate(a): q.append(v-sum(q[k-j]*b[j] for j in range(1,k+1)))
    return q

def vacuum(w):
    a=box(w,3)
    return div(mul(a,a),box(w,6))
if __name__=='__main__':
    for w in range(1,8):
        a=vacuum(w); m=3*w-2
        b2=counts(w)[2] if w>=2 else 0
        v=-a[8]-b2
        print(w,box(w,3)[4::2],box(w,6)[4::2],a[4::2],2*a[8]-m*m,b2,v)
