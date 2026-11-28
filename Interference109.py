"""Signed perturbation sum, checked against physical spin transfer on the 4-torus."""
from Score108 import Slice
from Plane107 import rank
import numpy as np


def xor_dot(a,b):
    return sum((u&v).bit_count() for u,v in zip(a,b))%2


class Dirichlet(Slice):
    def H(self,v):
        a,b,c,d = self.moves(v)
        return a^b^c^d

    def B(self,m,v):
        a,b = 0,v
        for _ in range(m):
            a,b = b,a^self.H(b)
        return a

    def inverse(self,source):
        out = [0]*self.l
        for i in range(2,self.l):
            for j,mask in enumerate(source[2:],2):
                if mask:
                    out[i] ^= self.B(min(i,j)-1,self.B(max(j,i),mask))
        for i in range(2,self.l):
            assert out[i-1]^out[(i+1)%self.l]^self.H(out[i])==source[i]
        return out

    def info(self,edge,a,b):
        j,site,axis = edge
        f = 1<<site
        source = [0]*self.l
        source[j] = f
        if axis==2:
            source[(j+1)%self.l] ^= f
        else:
            source[j] ^= self.moves(f)[2*axis]
        h = self.inverse(source)
        p,r = source[0]^h[-1],source[1]^h[2]
        e = (a&p).bit_count()+(b&r).bit_count()
        for i,m in enumerate(h):
            x,_,y,_ = self.moves(m)
            e += sum(v.bit_count() for v in (m,m&x,m&y,m&h[(i+1)%self.l]))
        return h,source,(-1)**(e%2)


def exact_subset(grid,edges,a,b):
    data = [grid.info(e,a,b) for e in edges]
    total = negative_pairs = 0
    for s in range(1<<len(edges)):
        v = 2**(len(edges)-s.bit_count())
        for i,(h,_,w) in enumerate(data):
            if s>>i&1:
                v *= w
                for j in range(i):
                    if s>>j&1 and xor_dot(h,data[j][1]):
                        v *= -1
                        if s.bit_count()==2:
                            negative_pairs += 1
        total += v
    return total,negative_pairs


def transfer(edges,a,b):
    # Each chosen bond is multiplied by 2+spin_i*spin_j.
    n = 16
    ids = np.arange(1<<n)
    grid = Slice(4)
    spin = [1-2*((ids>>i)&1) for i in range(n)]
    eplane = sum(spin[i]*spin[grid.moves(1<<i)[2*k].bit_length()-1]
                 for i in range(n) for k in (0,1))
    phase = 1-2*((eplane//4)%2)
    def arc(initial,layers,final):
        v = np.zeros(1<<n,dtype=complex)
        v[initial] = 1
        for j in layers:
            v *= phase
            for layer,i,k in edges:
                if layer==j and k<2:
                    other = grid.moves(1<<i)[2*k].bit_length()-1
                    v *= 2+spin[i]*spin[other]
            for i in range(n):
                boltzmann = 3 if (j,i,2) in edges else 1
                block = v.reshape(-1,2,1<<i)
                p,q = block[:,0].copy(),block[:,1].copy()
                block[:,0],block[:,1] = boltzmann*p-1j*q,boltzmann*q-1j*p
            v /= 256
        return v[final]
    return arc(a,[0],b)*arc(b,[1,2,3],a)


if __name__ == "__main__":
    for l in (4,8,16,32):
        g = Dirichlet(l)
        cols = [g.B(l//2,1<<i) for i in range(l*l)]
        assert rank(cols)==2*l and all(g.H(c)==0 for c in cols)
        # Incidence columns, then transpose incidence applied to each column.
        bondcols = []
        for i in range(l*l):
            for k in (0,2):
                v = cols[i]^cols[g.moves(1<<i)[k].bit_length()-1]
                moves = g.moves(v)
                bondcols.append((v^moves[1])|((v^moves[3])<<g.n))
        assert rank(bondcols)==2*l-2
        print(l,"central ranks",2*l,2*l-2)
    edges = [(2,0,0),(2,0,1),(3,0,0),(2,3,2),(3,0,2),(1,1,2),(0,5,0)]
    grid = Dirichlet(4)
    for a,b in [(0,0),(12345,23456),(0,17)]:
        pred,count = exact_subset(grid,edges,a,b)
        assert transfer(edges,a,b)==pred*transfer([],a,b)
        print("boundary",a,b,"weight ratio",pred,"negative pairs",count)
