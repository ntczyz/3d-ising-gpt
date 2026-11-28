"""Cubic-model leading spin amplitude: tree contraction versus physical subsets."""
from fractions import Fraction as Q
from functools import cache
from collections import Counter
from Animals44 import animals,nbr

def physical(adj,h):
    count=1<<len(adj)
    # Subset zeta transform: apply it one cardinality layer at a time.
    a=[Q(0)]*count
    a[0]=1
    for k in range(1,len(adj)+1):
        for s in range(1,count):
            if s.bit_count()!=k: continue
            edges=sum((s&mask).bit_count() for i,mask in enumerate(adj) if s>>i&1)//2
            d=h**(2*k-edges)
            u=(s-1)&s
            total=a[0]
            while u:
                total+=a[u];u=(u-1)&s
            a[s]=d*total/(1-d)
    return a[-1]

def poly_product(p,q):
    out=[Q(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):out[i+j]+=a*b
    return out

def amplitude(adj,h,root):
    def visit(i,parent):
        p=[Q(1)]
        for j in range(len(adj)):
            if (adj[i]>>j)&1 and j!=parent:
                p=poly_product(p,visit(j,i))
        if parent is None:
            return sum(a*h**(k+2)/(1-h**(k+2)) for k,a in enumerate(p))
        out=[Q(0)]*(len(p)+1)
        for k,a in enumerate(p,1):
            lead=h**k/(1-h**k)
            out[0]+=a*lead
            out[k]-=a*lead*(1-h)/(1-h**(k+1))
        return out
    return visit(root,None)

def run():
    # Every translation class through size seven. Reuse exactly isomorphic
    # rooted trees via their sorted child encodings.
    for group in animals(7):
        m=len(group[0]); shapes=Counter()
        for points in group:
            adj=tuple(sum(1<<j for j,v in enumerate(points) if v in nbr(*p)) for p in points)
            if sum(mask.bit_count() for mask in adj)!=2*(m-1):continue
            def code(i,p):
                return tuple(sorted(code(j,i) for j in range(m) if j!=p and adj[i]>>j&1))
            key=min(code(i,-1) for i in range(m))
            if not shapes[key]:
                for h in (Q(1,4),Q(625,1521)):
                    target=physical(adj,h)
                    assert all(amplitude(adj,h,i)==target for i in range(m))
            shapes[key]+=1
        print(m,len(group),sum(shapes.values()),len(shapes))
if __name__=='__main__':run()
def residue_check(max_size=8):
    from Animals44 import norm
    from itertools import combinations
    prime=2521 # prime, p-1 divisible by every n=2..9
    def power(a,n): return pow(a,n,prime)
    for m,group in enumerate(animals(max_size),1):
        n=m+1
        z=next(a for a in range(2,prime) if power(a,n)==1 and all(power(a,j)!=1 for j in range(1,n)))
        @cache
        def coeff(points):
            if not points:return 1
            vertices=set(points);component={points[0]};todo=list(component)
            while todo:
                p=todo.pop()
                for j in (vertices & set(nbr(*p)))-component:
                    component.add(j);todo.append(j)
            if len(component)<len(points):return coeff(norm(component))*coeff(norm(vertices-component))%prime
            k=len(points)
            edges=sum(len(vertices & set(nbr(*p))) for p in points)//2
            d=power(z,2*k-edges)
            subtotal=sum(coeff(norm(u)) for t in range(k) for u in combinations(points,t))%prime
            if k==m:return subtotal if d==1 else 0
            return d*subtotal*pow((1-d)%prime,-1,prime)%prime
        for points in group:
            sites=set(points)
            edges=sum(len(sites & set(nbr(*p))) for p in sites)//2
            top=1
            if edges==m-1:
                def visit(p,parent):
                    nonlocal top
                    size=1+sum(visit(j,p) for j in (sites & set(nbr(*p)))-{parent})
                    if parent is not None:
                        g=power(z,size)
                        top=top*(-g)*(1-z)*pow(((1-g)*(1-z*g))%prime,-1,prime)%prime
                    return size
                visit(points[0],None)
            else:top=0
            assert top==coeff(points)
        print('cleared pole at order',n,'all',len(group),'shapes verified mod',prime)
if __name__=='__main__':residue_check()
