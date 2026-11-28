"""Exact binary ranks and direct Gaussian-integer transfer of a physical 4x4 plane."""
import numpy as np


def neighbours(side):
    return [sum(1<<((i+dx)%side*side+(j+dy)%side)
                for dx,dy in ((1,0),(-1,0),(0,1),(0,-1)))
            for i in range(side) for j in range(side)]


def rank(cols):
    pivots = {}
    for value in cols:
        while value:
            i = value.bit_length()
            if i not in pivots:
                pivots[i] = value
                break
            value ^= pivots[i]
    return len(pivots)


def from_binary(side):
    adj = neighbours(side)
    size = side**2
    prev = [0]*size
    now = [1<<i for i in range(size)]
    record = []
    for m in range(1,side):
        nullity = size-rank(now)
        assert nullity == 2*side*((m & -m)-1)
        record.append(nullity)
        nxt = prev[:]
        for i,mask in enumerate(adj):
            while mask:
                bit = mask & -mask
                nxt[i] ^= now[bit.bit_length()-1]
                mask ^= bit
        prev,now = now,nxt
    return record


def from_spin_transfer():
    # For 16 spins the two plane phases independent of the configuration are 1.
    # Each step below is exactly 256 times the unitary transfer; divide common
    # powers of 2 after each step to keep both integer arrays within int64.
    side = 4
    sites = side**2
    indices = np.arange(1<<sites)
    cut = np.zeros_like(indices)
    for i in range(side):
        for j in range(side):
            p = i*side+j
            for q in (((i+1)%side)*side+j, i*side+(j+1)%side):
                cut += ((indices>>p)^(indices>>q)) & 1
    assert not np.any(cut%2)
    phase = 1-2*((cut//2)%2)
    for start in [0,1,12345]:
        real = np.zeros_like(indices)
        imag = np.zeros_like(indices)
        real[start] = 1
        for m in range(1,5):
            real *= phase
            imag *= phase
            for j in range(sites):
                r = real.reshape(-1,2,1<<j)
                i = imag.reshape(-1,2,1<<j)
                r0,r1 = r[:,0].copy(),r[:,1].copy()
                i0,i1 = i[:,0].copy(),i[:,1].copy()
                r[:,0],i[:,0] = r0+i1,i0-r1
                r[:,1],i[:,1] = r1+i0,i1-r0
            common = np.gcd.reduce(np.concatenate((np.abs(real),np.abs(imag))))
            real //= common
            imag //= common
            norm = real**2+imag**2
            support = np.flatnonzero(norm)
            expected = [65536,256,65536,1][m-1]
            assert support.size==expected and np.all(norm[support]==norm[support[0]])
            if m==1:
                one_real,one_imag = real.copy(),imag.copy()
            if m==2:
                # First two physical planes both set to 'start'. The other
                # two transfers close the period, giving the conjugate here.
                wr = one_real*real + one_imag*imag
                wi = one_imag*real - one_real*imag
                nr,ni = wr.sum(),wi.sum()
                assert nr or ni
                for chosen in [(0,), (0,1), (0,5), (0,1,4,5)]:
                    mask = sum(1<<i for i in chosen)
                    sign = 1
                    pairs = 0
                    spins = np.ones_like(indices)
                    for i in chosen:
                        hood = neighbours(side)[i]
                        pairs += (hood & mask).bit_count()
                        sign *= (-1)**(1+((start>>i)&1)+(start & hood).bit_count())
                        spins *= 1-2*((indices>>i)&1)
                    sign *= (-1)**(pairs//2)
                    assert (wr*spins).sum()==sign*nr and (wi*spins).sum()==sign*ni
            if m==4:
                assert support[0]==start and real[start]==1 and imag[start]==0
        print("physical transfer starting at",start,"support sizes 65536,256,65536,1")


if __name__ == "__main__":
    for side in [4,8,16,32]:
        print(side,from_binary(side))
    from_spin_transfer()
