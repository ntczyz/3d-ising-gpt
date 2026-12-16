"""Path independence, sign checks, and complete vertical reconstruction."""
from Planar189 import Kernel,F
from Lines189 import vertical,words
from Trace189 import Plane,logarithm
from Build189 import save
from math import factorial
from itertools import combinations
from time import perf_counter

def transform(a,N):
    # cosh(k)^N times lambda_activity(tanh k)
    m=len(a)
    co=[F(int(j%2==0),factorial(j)) for j in range(m)]
    si=[F(int(j%2==1),factorial(j)) for j in range(m)]
    tan=[F(0)]*m
    for n in range(m):tan[n]=si[n]-sum(tan[n-j]*co[j] for j in range(1,n+1))
    def conv(p,q):return [sum(p[i]*q[n-i] for i in range(n+1)) for n in range(m)]
    out=[F(0)]*m
    for v in reversed(a):
        out=conv(out,tan)
        out[0]+=v
    for _ in range(N):out=conv(out,co)
    return out

def check(w,h,weights):
    K=Kernel(w,h,weights)
    exact=K.enumeration()
    n=K.n
    assert all(K.spin(m)==v for m,v in enumerate(exact))
    path_tests=0
    for m in range(1<<len(weights)):
        if len(weights)>7 and m.bit_count()>2:continue
        D=[i for i in range(len(weights)) if m>>i&1]
        a=K.tagged(D)
        check=[sum(exact[K.mask(B)] for B in combinations(D,r)) for r in range(len(D)+1)]
        assert a==check
        path_tests+=1
    result=dict(shape=[w,h],weights=list(map(str,weights)),
        checked_masks=len(exact),checked_paths=path_tests)
    if n<=6:
        a=K.eigen(8)
        P=Plane(n,[(i,j,v.numerator,v.denominator) for (i,j),v in zip(K.edges,weights)])
        lam,log=P.bulk(8)
        assert transform(a,n)==lam
        result['vertical_activity']=list(map(str,a))
        if n<=4:
            lf=logarithm(a)
            funcs=[vertical(K.spin,i) for i in range(n)]
            for m in (1,3,5):
                terms=list(words(n,m))
                u=[sum(f(t) for t in terms) for f in funcs]
                assert sum(u)==(m+1)*lf[m+1]-(m-1)*lf[m-1]+int(m==1)*n
                result['s'+str(m)]=dict(count=len(terms),values=list(map(str,u)))
    return result
def run():
    rows=[]
    for w,h,sign in [(2,2,1),(2,2,-1),(2,3,-1),(3,3,1)]:
        v=[F(2,9) if sign>0 else F((-1)**j,j+2) for j in range(2*w*h-w-h)]
        if w==2 and h==3:v[2]=F(0)
        start=perf_counter()
        r=check(w,h,v)
        print(w,h,r['checked_paths'],round(perf_counter()-start,2),flush=True)
        rows.append(r)
    save('Planar',rows)
if __name__=='__main__':
    if not __debug__:raise ValueError('assertions required')
    run()
