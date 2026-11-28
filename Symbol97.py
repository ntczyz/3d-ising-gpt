"""Recover the bivariate characteristic and physical Perron factor exactly."""
from itertools import product
from pathlib import Path
from Root97 import orbits,fmpz_mat,run as physical_at_rational
from flint import fmpz_mpoly_ctx


def run(n):
    blocks=orbits(n)
    size=len(blocks)
    # Each polynomial row has total l1 norm 4^n at t=1. For a principal
    # minor its determinant l1 norm is bounded by the product of row norms.
    bits=size*(2*n+1)+2
    base=1<<bits
    powers=[1<<(j*bits) for j in range(5*n+1)]
    matrix=[]
    mask=(1<<n)-1
    def rot(x): return ((x<<1)&mask)+(x>>(n-1))
    for block in blocks:
        a,b=block[0]
        matrix.append([sum(powers[5*n-(a^c).bit_count()-(rot(a)^c).bit_count()
                                  -(b^d).bit_count()-(rot(b)^d).bit_count()-(c^d).bit_count()]
                           for c,d in block2) for block2 in blocks])
    characteristic=fmpz_mat(matrix).charpoly()
    data={}
    for j,raw in enumerate(characteristic):
        v=int(raw)
        k=0
        while v:
            digit=v%base
            if 2*digit>=base: digit-=base
            if digit: data[k,j]=digit
            v=(v-digit)//base
            k+=1
        assert k<=5*n*(size-j)+1
    ctx=fmpz_mpoly_ctx.get(["t","Y"])
    char=ctx.from_dict(data)
    unit,factors=char.factor()
    prod=ctx.constant(unit)
    for f,e in factors: prod*=f**e
    assert prod==char
    target={2:4,3:7,4:16,5:32}[n]
    physical,=[f for f,e in factors if f.degrees()[1]==target]
    print(n,"symbolic factors:",[(f.degrees(),e) for f,e in factors],flush=True)
    # Rational specialization: only this factor is large enough to contain
    # the independently certified Perron algebraic number.
    entries=sorted(physical.to_dict().items(),key=lambda kv:(kv[0][1],kv[0][0]))
    scaled=[0]*(target+1)
    for (i,j),c in entries:
        power=5*n*(target-j)-i
        assert power>=0
        scaled[j]+=int(c)*25**i*16**power
    expected=list(map(int,physical_at_rational(n)))
    assert scaled==[scaled[-1]*v for v in expected]
    dest=Path(__file__).with_name(f"Tube{n}x2-97.csv")
    text="power_t,power_Y,coefficient\n"+"".join(f"{i},{j},{c}\n" for (i,j),c in entries)
    if dest.exists(): assert text==dest.read_text()
    else: dest.write_text(text,encoding="ascii")


if __name__=="__main__":
    import sys
    for x in sys.argv[1:] or ("2","3","4"): run(int(x))
