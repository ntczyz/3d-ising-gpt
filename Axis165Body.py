"""Full periodic 4^3 contraction at exp(2K)=2 via an inverse port transform.
Only the fast integer array operations below need NumPy.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import json
import numpy as np
from Axis165 import kernel_check
from Gate165 import cube, parity


def local_weights():
    # Each port history uses its matching sector before the inverse Walsh transform.
    weights = []
    pure = cube(1)
    twisted = cube(-1)
    gates = [[pure[q] if parity(q)==a else twisted[q] for q in range(256)] for a in range(2)]
    for axis,order in kernel_check().items():
        if axis == 'z':
            continue
        w = []
        for x in range(256):
            y = sum(((x>>i)&1)<<k for k,i in enumerate(order))
            p = sum(a*3**(12-k) for k,a in enumerate(gates[parity(y)][y]))
            w.append(p)
        for i in range(8):
            for a in range(256):
                if not a>>i&1:
                    b = a^(1<<i)
                    w[a],w[b] = w[a]+w[b],w[a]-w[b]
        ok = []
        for x,z in enumerate(w):
            equal = sum(((x>>a)^(x>>b))&1 == 0 for a,b in
                        [(0,1),(1,2),(2,3),(3,0),(7,6),(6,5),(5,4),(4,7)]+
                        [(i,7-i) for i in range(4)])
            assert z==2**(12+equal)
            ok.append(equal)
        weights.append(ok)
    assert weights[0]==weights[1]
    return weights[0]


def orbits():
    # 16 translations, D4 and full spin reversal. Images on each 8-bit half are cached.
    permutations = set()
    for a,b,i,j,s in product(range(4),range(4),(1,-1),(1,-1),(0,1)):
        perm = []
        for v in range(16):
            x,y = v%4,v//4
            if s:
                x,y = y,x
            perm.append((a+i*x)%4+4*((b+j*y)%4))
        permutations.add(tuple(perm))
    assert len(permutations)==128
    tables = [tuple([sum(1<<p[h+k] for k in range(8) if m>>k&1) for m in range(256)]
               for h in (0,8)) for p in permutations]

    done = set()
    for u in range(65536):
        if u in done:
            continue
        orbit = {a[u&255]|b[u>>8] for a,b in tables}
        orbit.update({k^65535 for k in orbit})
        done.update(orbit)
        yield u,len(orbit)


def planes():
    # In each z step the four cubes supply the within-plane four-cycles
    # at both ends and all sixteen vertical edges. A and B cycles complement.
    exponents = []
    for shift in (0,1):
        loops = [[(x+i)%4+4*((y+j)%4) for i,j in [(0,0),(1,0),(1,1),(0,1)]]
                 for x,y in product(range(shift,4,2),repeat=2)]
        edges = [(loop[i],loop[(i+1)%4]) for loop in loops for i in range(4)]
        exponents.append([sum(((v>>i)^(v>>j))&1==0 for i,j in edges) for v in range(65536)])
    combined = [a+b for a,b in zip(*exponents)]
    # Check independent positive-coordinate nearest-neighbour count.
    edges = [(4*y+x,4*((y+j)%4)+(x+i)%4) for x,y in product(range(4),repeat=2)
             for i,j in [(1,0),(0,1)]]
    assert all(sum(((v>>a)^(v>>b))&1==0 for a,b in edges)==d
               for v,d in enumerate(combined))
    return combined


def compute():
    local_weights()
    degree = planes()
    assert Counter(degree)[32]==2 and Counter(degree)[28]==32
    assert all(v<=26 or v in (28,32) for v in degree)
    # Remove two fully aligned intermediate states. At most one of the
    # other 32 large terms can have the largest possible vertical weight.
    bound = 2**26*5**16+(2**28-2**26)*(4**16+31*4**15)
    assert bound < 2**64
    powers = np.array(degree,dtype=np.uint64)
    pop = np.array([v.bit_count() for v in range(65536)],dtype=np.uint64)
    rows = np.arange(65536,dtype=np.uint64)
    degree_pop = np.array(degree,dtype=np.int32)*17+pop.astype(np.int32)
    sorted_idx = np.argsort(degree_pop)
    groups = sorted(Counter(degree_pop).items())
    total = visits = 0
    for u,orbit in orbits():
        a = np.left_shift(np.uint64(1),powers+16-pop[rows^u])
        a[0] = a[-1] = 0
        for i in range(16):
            b = a.reshape((-1,2,1<<i))
            x,y = b[:,0],b[:,1]
            z = x+y
            x += z
            y += z
        if u in (0,1,3,5,0xFFFF):
            for w in (0,1,0xFFFF,0x37AC):
                check = sum(1 << (degree[v]+32-(u^v).bit_count()-(w^v).bit_count())
                            for v in range(1,65535))
                assert int(a[w])==check
        data = a[sorted_idx].tolist()
        off = acc = 0
        for pair,count in groups:
            d,w = divmod(int(pair),17)
            n = w+u.bit_count()
            adj = (1<<(64-n))+(1<<(32+n))
            acc += sum((z+adj)**2 for z in data[off:off+count])<<d
            off += count
        total += (acc<<degree[u])*orbit
        visits += 1
    assert visits < 500 and total % 16 == 2
    return dict(shape=[4,4,4],t='1/3',exp2K=2,edges=192,orbit_count=visits,
                butterfly_upper_bound=bound,spin_sum_2pow_equal=total,
                physical_Z_num=total//2,physical_Z_denom=2**95,even_polynomial_numerator=total<<128,
                even_polynomial_denominator=3**192)


if __name__=='__main__':
    out=compute()
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out)


