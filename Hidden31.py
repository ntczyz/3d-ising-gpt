"""Integer high-temperature boundary coefficients and rational log at all 512 visible states."""
from fractions import Fraction

EDGES = [3,6,24,48,192,384,9,18,36,72,144,288]
END = (1,3,5,7)
A = sum(1<<i for i in END)
N = 512

def layer(w, horizontal=EDGES):
    D = len(w)-1
    out = [a.copy() for a in w]
    for edge in horizontal:
        for k in range(D,0,-1):
            lo, hi = out[k-1], out[k]
            for m in range(N):
                hi[m] += lo[m ^ edge]
    return [[out[k-m.bit_count()][m] if k>=m.bit_count() else 0 for m in range(N)] for k in range(D+1)]

def transform(row):
    a = row.copy()
    j=1
    while j<N:
        for i in range(0,N,2*j):
            for k in range(i,i+j):
                x,y=a[k],a[k+j]
                a[k],a[k+j]=x+y,x-y
        j*=2
    return a

def logcross(w):
    amps = list(map(transform,w))
    dlog=[[0]*N]
    for k in range(1,len(w)):
        dlog.append([k*amps[k][x]-sum(dlog[j][x]*amps[k-j][x] for j in range(1,k)) for x in range(N)])
    return [Fraction(sum(a*(-1 if (A&s).bit_count()%2 else 1) for s,a in enumerate(row)),k*N) for k,row in enumerate(dlog) if k]

def run(D=14):
    w=[[int(k==0 and m==0) for m in range(N)] for k in range(D+1)]
    for n in range(1,8):
        w=layer(w)
        print(n,[(k,v) for k,v in enumerate(logcross(w),1) if v])
    w=[[int(k==0 and m==0) for m in range(N)] for k in range(D+1)]
    branches=layer(w,[(1<<4)|(1<<j) for j in END])
    bare=[[x if (m & ~A)==0 else 0 for m,x in enumerate(row)] for row in branches]
    print('bare four-arm star',logcross(bare))
if __name__=='__main__':
    run()

