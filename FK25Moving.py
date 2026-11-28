import sympy as s
a,k,L=s.symbols('a k L')
def c(i):
    return [a if j==i else a*a for j in range(3)]
def block(i,r):
    w=c(i)
    return s.Matrix([[1]+[w[j]*r[j] for j in range(3)]]+
      [[w[p]]+[r[q]*(1 if p==q else w[3-p-q]) for q in range(3)] for p in range(3)])
def old(i):
    return block(i,[k*L if j==i else k for j in range(3)])
def word(seq):
    M=s.eye(4)
    for i in seq:M=M*old(i)
    return (M[0,0])
if __name__=='__main__':
    P=1+2*a+2*a*a
    print(s.factor((word([0,0,1])-word([0,1,0])).subs(L,P)))
def exact_checks():
    from fractions import Fraction as F
    from itertools import product
    from math import prod
    a=F(81,1681)
    L=1+2*a+2*a*a
    D=L+2*a**3
    W=a*a*L+2*a**4
    k=a**3/L
    def axis(i,x,y):return [x if j==i else y for j in range(3)]
    cs=[axis(i,a,a*a) for i in range(3)]
    zz=[axis(i,a*L,a*a) for i in range(3)]
    def weight(i,j):return [k*z/v for z,v in zip(zz[i],cs[j])]
    def apply(i,j,p):
        r=weight(i,j)
        c=cs[i]
        # r_AB r_AC / r_BC etc. are squared physical branch weights
        assert max(r[u]*r[v]/r[3-u-v] for u,v in ((0,1),(0,2),(1,2))) <= a
        d=[ri*pi for ri,pi in zip(r,p[1:])]
        return [p[0]+sum(x*y for x,y in zip(c,d))]+[
            c[u]*p[0]+sum(d[v]*(1 if u==v else c[3-u-v]) for v in range(3))
            for u in range(3)]
    def propagate(seq,matched):
        p=[F(1),F(0),F(0),F(0)]
        x,y=F(1),F(0)
        nxt=0
        for i in reversed(seq):
            p=apply(i,nxt if matched else i,p)
            x,y=x+k*W*y,x+k*D*y
            nxt=i
        return p[0],x
    for n in range(6):
        for w in product(range(3),repeat=n):
            x,y=propagate(w,True)
            assert x==y
            u,_=propagate(w,False)
            switches=sum(i!=j for i,j in zip(w,w[1:]))
            assert a**switches*x <= u <= x/a**switches
    print('364 words verified at t=9/41; all squared effective spine weights <=t^2')
if __name__=='__main__':exact_checks()
