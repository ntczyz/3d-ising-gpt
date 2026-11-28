"""Index-seven cubic decimation. Count path extensions with the last square forbidden."""
from functools import cache
from fractions import Fraction as Q
from itertools import product,combinations
D=(1,-1,2,-2,3,-3) # signed axis increments and residue changes coincide
def square(a,b,c,d):
    return a==-c and b==-d
@cache
def allowed(r,hist):
    return tuple(d for d in D if (r+d)%7 and (not hist or d!=-hist[-1])
                 and not(len(hist)>=3 and square(*hist[-3:],d)))
@cache
def extensions(r,hist,n):
    if not n:return 1
    return sum(extensions((r+d)%7,(hist+(d,))[-3:],n-1) for d in allowed(r,hist))
def bound(n):
    return max(extensions(r,(d,),n) for r in range(1,7) for d in D if (r-d)%7)
if __name__=='__main__':
    for n in (3,4,5,8,10,12,16,20):
        b=bound(n)
        print(n,b,b**(1/n))
steps=(1,-1,32,-32,1024,-1024)
def all_saw(r,previous,extra):
    seen={0,-steps[previous]}
    def visit(r,x,n):
        if n==0:return 1
        total=0
        for s,d in zip(steps,D):
            dest=x+s; v=(r+d)%7
            if v and dest not in seen:
                seen.add(dest);total+=visit(v,dest,n-1);seen.remove(dest)
        return total
    return visit(r,0,extra)
if __name__=='__main__':
    vals=[[all_saw(r,i,8) if (r-d)%7 else 0 for i,d in enumerate(D)] for r in range(1,7)]
    print(vals)
    print('8-step maximum',max(map(max,vals)))

def compare_marginals():
    from math import prod
    sites=list(product(range(3),range(2),range(2)))
    edges=[(i,j) for i,j in combinations(range(len(sites)),2)
           if sum(abs(a-b) for a,b in zip(sites[i],sites[j]))==1]
    retained=[i for i,(x,y,z) in enumerate(sites) if (x+2*y+3*z)%7==0]
    assert retained==[0,11]
    adj={i:{b if a==i else a for a,b in edges if i in (a,b)} for i in range(12)}
    def message(root,fields,r):
        ns=sorted(adj[root]&fields.keys())
        result=fields[root]
        child=dict(fields);del child[root]
        for v in ns:child[v]/=r
        for v in ns:
            child[v]*=r
            z=message(v,child,r)
            result*=(r*z+1)/(z+r)
            child[v]*=r
        return result
    for r in (Q(3,2),Q(5,3)):
        for pinned in (-1,1):
            fields={i:r**(pinned if 11 in adj[i] else 0) for i in range(11)}
            odds=message(0,fields,r)
            masses=[Q(0),Q(0)]
            for spins in product((-1,1),repeat=11):
                s=spins+(pinned,)
                masses[int(s[0]>0)]+=r**sum(s[i]==s[j] for i,j in edges)
            assert odds==masses[1]/masses[0]
            print('conditional check',r,pinned,float(odds/(1+odds)))
if __name__=='__main__':compare_marginals()
