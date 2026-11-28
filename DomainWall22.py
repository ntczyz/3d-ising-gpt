"""Independent layer enumeration through six units of excess area."""
from collections import Counter
from itertools import product

def audit(L,H):
    area=L*L
    full=(1<<area)-1
    edges=[(i+L*j,(i+1)%L+L*j) for i in range(L) for j in range(L)]
    edges += [(i+L*j,i+L*((j+1)%L)) for i in range(L) for j in range(L)]
    packed=[]
    for s in range(1,full):
        cross=sum(((s>>a)^(s>>b))&1 for a,b in edges)
        assert cross>=4
        if cross<=6:
            packed.append((s,cross))
    for twist in (False,True):
        total=Counter()
        roof=Counter()
        def record(layers,cross):
            walls=[a^b for a,b in zip(layers,layers[1:])]
            walls.append(layers[-1]^layers[0]^(full if twist else 0))
            vertical=sum(w.bit_count() for w in walls)
            extra=vertical+cross-(area if twist else 0)
            if extra<=6:
                total[extra]+=1
                if vertical==(area if twist else 0):
                    roof[extra]+=1
        for v in product((0,full),repeat=H):
            record(v,0)
        for z in range(H):
            for v in product((0,full),repeat=H-1):
                for mask,cross in packed:
                    record(v[:z]+(mask,)+v[z:],cross)
        if twist:
            assert total=={0:2*H,4:4*H*area,6:2*H*(H+2)*area}
            assert roof=={0:2*H,4:4*H*area,6:8*H*area}
        else:
            assert total=={0:2,6:2*H*area}
        print(L,H,'AP' if twist else 'P',dict(sorted(total.items())))
if __name__=='__main__':
    for H in (3,4,5):
        audit(4,H)
