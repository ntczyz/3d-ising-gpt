from collections import Counter
from itertools import product
from LocalFeedback35 import build,colour

def families36():
    from Jet36 import templates
    u,g=templates()
    result=Counter()
    for mult,one,two in [(2,u[0],u[4]),(2,u[1],u[3]),(1,u[2],u[2])]+[(-1,gg,gg) for gg in g]:
        for (A,va),(B,vb) in product(one.items(),two.items()):
            def spec(w): return (w[0][0],w[1:],1)
            flag=A[0][1]+sum(d for h,d in A[1:])
            assert flag==B[0][1]+sum(d for h,d in B[1:])
            result[(flag,*sorted([spec(A),spec(B)]))]+=mult*va*vb
    return [(v,*p) for p,v in result.items() if v]

if __name__=="__main__":
    from time import perf_counter
    fam=families36(); print(len(fam),flush=True)
    for i in (0,5,20,45,70,100,120):
        if i>=len(fam):continue
        c,d,a,b=fam[i]; tic=perf_counter()
        T,t=build(a,b)
        print(i,len(T),sum(len(row) for row in T),perf_counter()-tic,flush=True)
