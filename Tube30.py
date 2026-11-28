"""Exact origin and small-prime certificate for the physical six-spin tube."""

from sympy import Matrix
edges=[(5,4),(4,3),(3,2),(2,5),(1,0),(4,1),(3,0)]
def horizontal(x):
    return sum(((x>>a)^(x>>b))&1 for a,b in edges)
def perm(x,order):
    return sum(((x>>a)&1)<<i for i,a in enumerate(order))
def canon(x):
    row=perm(x,[1,0,5,4,3,2])
    col=lambda a:perm(a,[2,5,0,3,4,1])
    return min(min(i,63-i) for i in [x,row,col(x),col(row)])
reps=sorted({canon(x) for x in range(64)})
def certificate(q,prime):
    block=Matrix([[sum(pow(q,horizontal(x)+(x^y).bit_count(),prime) for x in range(64) if canon(x)==r)%prime for r in reps] for y in reps])
    end=Matrix([[sum(pow(q,horizontal(x),prime) for x in range(64) if canon(x)==r)%prime for r in reps]])
    v=Matrix.ones(len(reps),1)
    coeff=[]
    for n in range(27):
        coeff.append((end*v)[0]%prime)
        v=(block*v)%prime
    hankel=Matrix(14,14,lambda i,j:coeff[i+j])
    return coeff,int(hankel.det())%prime,hankel
if __name__=='__main__':
    q,prime=51,101
    coeff,det,H=certificate(q,prime)
    print(reps,coeff,det)
    print(H.inv_mod(prime).tolist() if det else 'singular')

