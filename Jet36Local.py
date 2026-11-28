"""Assemble order-four signed families; use the genuine column rules of LocalFeedback35."""
from collections import Counter
from Jet36 import templates
from LocalFeedback35 import build,iterate,colour

def groups():
    u,g=templates()
    table=Counter()
    for coeff,A,B in [(2,u[0],u[4]),(2,u[1],u[3]),(1,u[2],u[2])]+[(-1,v,v) for v in g]:
        for a,x in A.items():
            for b,y in B.items():
                def spec(w): return (w[0][0],w[1:],1)
                offset=sum(t for h,t in a)
                assert sum(t for h,t in b)==offset
                table[(offset,*sorted([spec(a),spec(b)]))]+=coeff*x*y
    return [(f,*key) for key,f in table.items() if f]

def compute(wmax,y=1):
    from fractions import Fraction
    sums=[Fraction(0) for i in range(wmax+1)]
    sizes=[]
    for idx,(f,offset,a,b) in enumerate(groups()):
        ts,target=build(a,b)
        sizes.append(len(ts))
        v=iterate(ts,target,y,wmax)
        for w,val in enumerate(v):
            sums[w]+=f*val*Fraction(y)**(-offset)
        colour.cache_clear()
    print('graphs',len(sizes),'total states',sum(sizes),'max',max(sizes),flush=True)
    return list(map(int,sums))
if __name__=='__main__':
    import sys
    w,y=map(int,sys.argv[1:])
    vals=compute(w,y)
    print('all',vals)
    print('nonvac',[p+(3*i-2 if i else 0) for i,p in enumerate(vals)])
