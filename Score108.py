"""First derivatives at K=i*pi/4 from binary sources and physical spin transfer."""
import numpy as np


class Slice:
    def __init__(self,l):
        self.l = l
        self.n = l*l
        self.all = (1<<self.n)-1
        self.left = sum(1<<(i*l) for i in range(l))

    def moves(self,v):
        l = self.l
        right = self.left<<(l-1)
        return (((v<<l)&self.all)|(v>>(self.n-l)),
                (v>>l)|((v<<(self.n-l))&self.all),
                ((v & ~right)<<1)|((v & right)>>(l-1)),
                ((v & ~self.left)>>1)|((v & self.left)<<(l-1)))

    def descriptor(self,j,axis):
        l = self.l
        src,h = [0]*l,[0]*l
        src[j] = 1
        if axis==2:
            src[(j+1)%l] ^= 1
        else:
            src[j] ^= self.moves(1)[2*axis]
        for k in range(l-1,1,-1):
            f = src[k]
            h[k-1] = f
            for v in self.moves(f):
                src[k-1] ^= v
            src[k-2] ^= f
        power = 0
        for k,f in enumerate(h):
            x,_,y,_ = self.moves(f)
            power += sum(v.bit_count() for v in (f,f&x,f&y,f&h[(k+1)%l]))
        return src[0],src[1],(-1)**(power%2)

    def table(self):
        rows = {}
        for j in range(self.l):
            for axis in range(3):
                p,q,sign = self.descriptor(j,axis)
                for _ in range(self.l):
                    for _ in range(self.l):
                        assert (p,q) not in rows and (p or q)
                        rows[p,q] = sign
                        p,q = self.moves(p)[2],self.moves(q)[2]
                    p,q = self.moves(p)[0],self.moves(q)[0]
        assert sum(bool(p and q) for p,q in rows)==3*self.l**3-4*self.n
        return rows


def spin_check(rows):
    index = np.arange(65536)
    eplane = np.zeros_like(index)
    for i in range(4):
        for j in range(4):
            a = i*4+j
            for b in (((i+1)%4)*4+j,i*4+(j+1)%4):
                eplane += 1-2*(((index>>a)^(index>>b)) & 1)
    phase = 1-2*((eplane//4)%2)
    def propagate(start,steps,end):
        v = np.zeros(65536,dtype=complex)
        dv = v.copy()
        v[start] = 1
        for _ in range(steps):
            dv = phase*(dv+eplane*v)
            v *= phase
            for j in range(16):
                a = v.reshape(-1,2,1<<j)
                b = dv.reshape(-1,2,1<<j)
                a0,a1 = a[:,0].copy(),a[:,1].copy()
                b0,b1 = b[:,0].copy(),b[:,1].copy()
                b[:,0],b[:,1] = b0-1j*b1+a0+1j*a1,b1-1j*b0+a1+1j*a0
                a[:,0],a[:,1] = a0-1j*a1,a1-1j*a0
            dv /= 256
            v /= 256
        return v[end],dv[end]
    for a,b in [(0,0),(0,17),(12345,23456),(65535,7)]:
        u,du = propagate(a,1,b)
        v,dv = propagate(b,3,a)
        score = sum(sign*(-1)**(((a&p).bit_count()+(b&q).bit_count())%2)
                    for (p,q),sign in rows.items())
        assert du*v+u*dv == score*u*v and u*v!=0
        print("boundary",a,b,"log derivative",score)


if __name__ == "__main__":
    for l in (4,8,16,32):
        rows = Slice(l).table()
        p,q,_ = Slice(l).descriptor(l//2,0)
        assert q.bit_count()==l*l//2 and p!=0
        print("L",l,"bonds",len(rows),"mixed",3*l**3-4*l*l,
              "witness plane weights",p.bit_count(),q.bit_count())
        if l==4:
            spin_check(rows)
