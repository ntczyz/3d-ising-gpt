"""Six line functions plus the common antiperiodic lift. Exact GF(2) certificates."""
from itertools import product
from functools import reduce
from operator import xor
from math import gcd,prod
from pathlib import Path
import json

from Axis166 import rank, grid, generators
from Gate166Forced import labels

pairs = ((0,1),(0,2),(1,2))
axes = 'xyz'


def dimension(shape):
    return 2*sum(gcd(shape[i],shape[j]) for i,j in pairs)-3


def forced_count(shape):
    return 2*prod(q-1 for q in shape) + dimension(shape)-2


def free_blocks(shape):
    """Axis-permuted crosses on A and a short diagonal on B."""
    i,j,k = sorted(range(3),key=lambda d: shape[d])
    a,b,c = shape[i],shape[j],shape[k]
    for d in (0,1):
        for x in grid(shape):
            xi,yj,z = x[i],x[j],x[k]
            yield (xi==z%a or yj==z%b) if d==0 else (xi==z%a and yj==z%b and z<c-1)


def relations(columns):
    """Basis of all choices of columns whose XOR vanishes."""
    piv = {}
    for i,x in enumerate(columns):
        u = 1<<i
        while x:
            p = x.bit_length()-1
            if p not in piv:
                piv[p] = x,u
                break
            a,b = piv[p]
            x ^= a
            u ^= b
        if not x:
            yield u


def build(shape,periodic_only=False):
    """One integer per physical site. Bit j is its value in basis field j."""
    d = gcd(*shape)
    names = []
    def fresh(s):
        v = 1<<len(names)
        names.append(s)
        return v
    ramp = fresh("all six floor(r/gcd(m,n,p))") if not d%2 and not periodic_only else 0
    slots = []
    for i,j in pairs:
        g,k = gcd(shape[i],shape[j]),3-i-j
        for sign in (-1,1):
            tag = axes[i]+('+' if sign==1 else '-')+axes[j]
            a,b = (i+1,j+1) if sign==1 else (0,k+1)
            table = [0]*g
            for residue in range(1,g):
                if ramp and (i,j,sign,residue)==(0,1,-1,1):
                    continue
                table[residue] = fresh(f"{tag}={residue} mod {g}")
            constant = fresh(f"{tag}:constant") if sign==-1 else 0
            slots.append((i,j,sign,a,b,g,table,constant))

    def diag(x):
        out = [0]*4
        for i,j,sign,a,b,g,table,c in slots:
            r = x[i]+sign*x[j]
            val = table[r%g]^c^(ramp if r//d%2 else 0)
            out[a] ^= val
            out[b] ^= val
        return out

    sites = {}
    for x in grid(shape):
        h = diag(x)
        assert not reduce(xor,h)
        for i,L in enumerate(shape):
            shift = tuple(t+(L if j==i else 0) for j,t in enumerate(x))
            assert h==diag(shift)
        for bits in grid((2,2,2)):
            loc = tuple(2*i+s for i,s in zip(x,bits))
            v = bits.index(1)+1 if sum(bits)==1 else bits.index(0)+1 if sum(bits)==2 else 0
            sites[loc] = h[v]
    return names,sites


def check(shape,detail=False):
    sides = tuple(2*q for q in shape)
    g = 2*prod(shape)
    d = dimension(shape)
    f = forced_count(shape)
    q = gcd(*shape)
    names,G = build(shape)
    assert len(names)==rank(G.values())==d
    if q%2==0:
        old_names,ordinary = build(shape,periodic_only=True)
        assert len(old_names)==d and rank(ordinary.values())==d-1
    full_labels,full = generators(shape)
    assert len(full_labels)==2*(sum(shape[i]*shape[j] for i,j in pairs)-sum(shape))+4
    diag_check,restricted = [],[]
    removed = list(free_blocks(shape))
    a0,b0,c0 = sorted(shape)
    assert sum(removed)==c0*(a0+b0)-1
    for offset in (0,1):
        for x in grid(shape):
            def at(bits):
                return tuple((2*i+offset+b)%s for i,b,s in zip(x,bits,sides))
            h = [G[at(bits)] for bits in grid((2,2,2))]
            assert h[:4]==h[4:][::-1] and not reduce(xor,h[:4])
            if removed[len(diag_check)]:
                for e in [(1,0,0),(0,1,0),(0,0,1)]:
                    restricted.append(full[at((0,0,0))]^full[at(e)])
            diag_check.append(full[at((0,0,0))]^full[at((1,1,1))])
    assert rank(restricted)==len(full_labels)-1
    # Construct all feasible forced flags from the low-dimensional check matrix.
    basis = list(relations(diag_check))
    assert len(basis)==rank(basis)==f
    # Compare with the actual local moment rows from the original formulation.
    blocks = tuple(labels(shape))
    all_rank = rank(w for b in blocks for w in b)
    equal_rank = rank(w for a,b,c,e in blocks for w in (a,b^c,b^e))
    assert 4*g-all_rank==len(full_labels)
    assert 3*g-equal_rank==d and all_rank-equal_rank==f
    assert rank(diag_check)==g-f
    rows = [a for a,_,_,_ in blocks]
    rows += [w for omit,(_,b,c,e) in zip(removed,blocks) if not omit for w in (b^c,b^e)]
    dim0 = rank(rows)
    rows += [b for omit,(_,b,_,_) in zip(removed,blocks) if not omit]
    proj = rank(rows)-dim0
    assert proj==g-sum(removed)
    result = dict(mnp=shape,g=g,gcd=q,full_affine=len(full_labels),
                  diagonal=d,periodic_only=d-int(not q%2),
                  equal_rows=equal_rank,all_rows=all_rank,
                  flag_checks=g-f,forced_rank=f,projected_free_bits=proj)
    if detail:
        result['released_blocks_A_then_B_xyz_lexicographic'] = [
            i for i,omit in enumerate(removed) if omit]
        # Independent direct elimination, including reconstruction of physical witnesses.
        vv = {x:i for i,x in enumerate(grid(sides))}
        ecols = [0]*len(vv)
        for j,(a,b,c,e) in enumerate(blocks):
            for k,w in enumerate((a,b^c,b^e)):
                while w:
                    bit = w & -w
                    ecols[bit.bit_length()-1] ^= 1<<(3*j+k)
                    w ^= bit
        projected = []
        for v in relations(ecols):
            z = 0
            for j,(a,b,c,e) in enumerate(blocks):
                val = (v&b).bit_count()%2
                assert not (v&a).bit_count()%2
                assert val==(v&c).bit_count()%2==(v&e).bit_count()%2
                z |= val<<j
            projected.append(z)
        assert rank(projected)==rank(projected+basis)==f
        result['D_basis_labels'] = names
        result['vertex_basis_rows_xyz_lexicographic'] = [hex(G[x]) for x in grid(sides)]
        result['forced_flag_basis_A_then_B_xyz_lexicographic'] = [hex(x) for x in basis]
    return result


if __name__=='__main__':
    shapes = list(product(range(1,7),repeat=3))+[
        (7,7,7),(8,8,8),(9,9,9),(10,10,10),
        (4,6,8),(8,4,6),(8,10,4),(4,8,12),(6,9,12),(7,8,11),(2,6,10)]
    cert = [check(s,s in ((2,2,2),(2,3,4),(3,3,3))) for s in shapes]
    print('shapes',len(cert),'all_even',sum(q['gcd']%2==0 for q in cert))
    print('cube side / diagonal / forced_rank',
          [(2*i,i*6-3,forced_count((i,i,i))) for i in range(1,11)])
    Path(__file__).with_suffix('.json').write_text(json.dumps(cert,indent=2)+'\n',encoding='utf-8')
