"""Independent integer return-count certificate for the high-temperature bound."""
from collections import Counter
from fractions import Fraction
from math import comb


def closed_counts(kmax):
    # For each unrestricted walk return, choose the axis multiplicities of
    # the + steps; the - steps must use the same multinomial multiplicities.
    moments = [comb(2*k,k)*sum((comb(k,i)*comb(k-i,j))**2
                for i in range(k+1) for j in range(k-i+1)) for k in range(kmax+1)]
    p0, p1 = [1], [0,1]
    returns = [1]
    for n in range(2,2*kmax+1):
        p2 = [0]+p1
        backtracks = 6 if n == 2 else 5
        for i,coefficient in enumerate(p0):
            p2[i] -= backtracks*coefficient
        if n % 2 == 0:
            returns.append(sum(p2[2*i]*moments[i] for i in range(n//2+1)))
        p0,p1 = p1,p2
    return returns


def short_direct(kmax):
    dirs = [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
    walks={((0,0,0),-10):1}
    ret=[1]
    for n in range(1,2*kmax+1):
        nxt=Counter()
        for ((x,y,z),prev),ways in walks.items():
            for i,(dx,dy,dz) in enumerate(dirs):
                if prev != (i ^ 1):
                    nxt[((x+dx,y+dy,z+dz),i)] += ways
        walks=nxt
        if n%2==0:
            ret.append(sum(walks[(0,0,0),i] for i in range(6)))
    return ret


if __name__=="__main__":
    n=160
    tau=Fraction(97,500)
    seq=closed_counts(n)
    assert short_direct(6)==seq[:7]
    finite=sum(seq[k]*tau**(2*k)/2 for k in range(1,n+1))
    tail=Fraction(3,5)*(5*tau)**(2*n+2)/(1-(5*tau)**2)
    assert finite<Fraction(11,200) and tail<Fraction(1,1000)
    assert finite+tail<Fraction(7,125)
    print("Lengths 0,2,...,12:",seq[:7])
    print("Rooted finite and tail bounds:",float(finite),float(tail))
    print("Certified activity scale:",(1-Fraction(7,125))*tau)
