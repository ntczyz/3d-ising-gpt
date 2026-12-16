"""Round 188. Positive separations only. No moments, polynomial fit or target values as input.
Exact Taylor transfer in the quotient by the Perron line on free transverse rectangles.
Entries are Python integers, including all convolutions. NumPy is used for indexing.
"""
from collections import Counter
from pathlib import Path
from hashlib import sha256
from math import comb
import json
import numpy as np

def product(f, g):
    """Multiply a vector series by a scalar series modulo t**len(f)."""
    z = f.copy()
    z[:] = 0
    for j, x in enumerate(g):
        if x: z[j:] += f[:len(f)-j] * x
    return z

def divide(f, g):
    assert g[0] == 1
    z = f.copy()
    for i in range(1, len(f)):
        for j in range(1, i+1):
            if g[j]: z[i] -= z[i-j] * g[j]
    return z

def dot(f, g):
    return np.array([sum(f[j-k] @ g[k] for k in range(j+1))
                     for j in range(len(f))], dtype=object)

def orbit(W, H, x, y):
    return min(x, W-2-x), min(y, H-1-y)

def section(W, H, order, last):
    size=W*H
    masks=np.array([i for i in range(1 << size) if i.bit_count()%2==0],dtype=np.int64)
    # For even subsets, discarding the low bit gives their exact index.
    assert np.array_equal(masks >> 1, np.arange(len(masks)))
    pop=np.array([int(i).bit_count() for i in masks])
    def e(x,y,dx=1,dy=0):
        return (1 << (x+W*y)) ^ (1 << (x+dx+W*(y+dy)))
    gates=[(masks ^ e(x,y,dx,dy)) >> 1
           for dx,dy in [(1,0),(0,1)] for x in range(W-dx) for y in range(H-dy)]
    def D(f):
        out=f.copy()
        for perm in gates:
            out[1:] += out[:-1,perm]
        return out
    # U is V/t^2 on nonempty even masks, with its empty row deleted (set to zero).
    groups=[(k-2, np.where(pop==k)[0]) for k in range(2,min(order+2,size)+1,2)]
    def U(f):
        out=np.zeros_like(f)
        for shift,cols in groups:
            out[shift:,cols]=f[:len(f)-shift,cols]
        return out
    def unit():
        v=np.zeros((order+1,len(masks)),dtype=object)
        v[0,0]=1
        return v
    v=unit()
    for it in range(order//2+2):
        left=D(v)
        alpha=left[:,0].copy()
        w=divide(U(left),alpha)
        nxt=unit()
        nxt[2:]=w[:-2]
        if np.array_equal(nxt,v): break
        v=nxt
    else: raise AssertionError("Perron iteration did not stabilize")
    # v=1+t^2 w, l=Dv, l v has constant coefficient 1.
    Z=dot(left,v)
    assert Z[0]==1
    counts=Counter(orbit(W,H,x,y) for x in range(W-1) for y in range(H))
    S=[[0]*(order//2+1) for _ in range(last)]
    by_root={}
    for (x,y),mult in sorted(counts.items()):
        chi=(masks^e(x,y))>>1
        b=v[:,chi]
        # The determinant below centers the two insertions internally.
        # It uses no zero-distance covariance or bulk energy coefficients.
        B=dot(left,b)
        read=product(left[:,chi],Z)-product(left,B)
        assert not any(dot(read,v))
        h=b-product(v,b[:,0])
        rows=[]
        for n in range(1,last+1):
            a=D(h)
            h=divide(U(a)-product(w,a[:,0]),alpha)
            assert not any(h[:,0])
            m=divide(divide(dot(read,h),Z),Z)
            assert m[0]==1 and not any(m[1::2])
            row=[int(z) for z in m[::2]]
            rows.append(row)
            for r,z in enumerate(row):
                S[n-1][r]+=mult*z
        by_root[f'{x},{y}']=dict(multiplicity=mult,M=rows)
    return dict(sum=S,orbits=by_root)

def compute(R=5, last=14):
    boxes={}
    for l in range(R+1):
        for i in range(l+1):
            W,H=2+i,1+l-i
            boxes[f'{W}x{H}']=section(W,H,2*R,last)
            print(f'{W}x{H} complete',flush=True)
    # Two independent ways to collect minimal transverse supports.
    rows=[]
    for n in range(1,last+1):
        row=[]
        for r in range(R+1):
            def s(i,j):
                if min(i,j)<0: return 0
                return boxes[f'{2+i}x{1+j}']['sum'][n-1][r]
            val=sum((-1)**d*comb(3,d)*s(i,r-d-i) for d in range(4)
                    for i in range(r-d+1))
            def exact(i,j):
                return sum((-1)**(a+b)*comb(2,a)*comb(2,b)*s(i-a,j-b)
                           for a in range(3) for b in range(3))
            assert val==sum(exact(i,j) for i in range(r+1) for j in range(r+1-i))
            for l in range(r+1,R+1):
                assert all(exact(i,l-i)==0 for i in range(l+1))
            row.append(val)
        rows.append(row)
    return dict(description='M[n-1][r] = [t^(2n+2r)] c_n. Positive n only, free rectangles, infinite length.',
                source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                M=rows,boxes=boxes)

if __name__=='__main__':
    data=compute()
    dst=Path(__file__).with_suffix('.json')
    out=(json.dumps(data,indent=1)+'\n').encode()
    if dst.exists() and dst.read_bytes()!=out:
        raise SystemExit('Refusing to replace different frozen data.')
    dst.write_bytes(out)
    print('frozen sha256',sha256(out).hexdigest())
    print('positive rows',data['M'])
