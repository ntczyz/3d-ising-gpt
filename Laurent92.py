"""All local spin moments in the dyadic periodic limit at K=i*pi/4."""
from itertools import product

STEPS=tuple(tuple(s if i==j else 0 for j in range(3))
            for i in range(3) for s in (-1,1))


def shift(p,v):
    return tuple(a+b for a,b in zip(p,v))


def adjacency(support):
    result=set()
    for p in support:
        result.symmetric_difference_update(shift(p,v) for v in STEPS)
    return result


def divide_source(source):
    # Cancel the highest longitudinal layer using the +z term. Multiplying
    # by a global z-shift makes this ordinary monic quadratic division.
    remainder=set(source)
    floor=min((p[2] for p in remainder),default=0)
    witness=set()
    while remainder:
        level=max(p[2] for p in remainder)
        if level<floor+2: break
        layer={(x,y,z-1) for x,y,z in remainder if z==level}
        witness.update(layer)
        remainder.symmetric_difference_update(adjacency(layer))
    assert adjacency(witness)^remainder==set(source)
    return witness,remainder


def moment(source):
    witness,remainder=divide_source(source)
    if remainder: return 0
    internal=sum(shift(p,v) in witness for p in witness for v in STEPS)//2
    return (-1)**((len(witness)+internal)%2)


if __name__=='__main__':
    from Gauss92 import cubic,source_summer
    from random import Random
    rng=Random(92)
    sites,_,black,white,rows=cubic((16,16,16))
    _,total=source_summer(rows)
    lookup={sites[v]:(color,idx) for color,part in enumerate((black,white))
            for idx,v in enumerate(part)}
    points=list(product(range(-1,2),repeat=3))
    for _ in range(100):
        start=set(rng.sample(points,rng.randrange(9)))
        for src in (start,adjacency(start)):
            masks=[0,0]
            for p in src:
                color,i=lookup[tuple(a%16 for a in p)]
                masks[color]|=1<<i
            assert total(*masks)==moment(src)*total()
    for r in (1,2,4,8,16):
        shell={tuple(a*r for a in v) for v in STEPS}
        assert moment(shell)==(-1 if r==1 else 1)
    print("200 finite/infinite comparisons and five octahedra matched")
