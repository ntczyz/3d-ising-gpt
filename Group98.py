"""Find a large prime cycle on each physical Perron polynomial at q=5/4."""
from pathlib import Path
from Root97 import fmpz_mat
from flint import fmpz, nmod_poly
from sympy import primerange, isprime

def generate():
    path = Path(__file__).parent
    rows = []
    for block in (path / 'Perron97.txt').read_text().split('n=')[1:]:
        header, *lines = block.strip().splitlines()
        n = int(header.split()[0])
        if n < 4:
            continue
        coefficients = [fmpz(s.strip()) for s in lines if s.strip()]
        d = len(coefficients)-1
        for p in primerange(3, 3000):
            f = nmod_poly([int(c % p) for c in coefficients], p)
            if f.gcd(f.derivative()) != 1:
                continue
            factors = f.factor()[1]
            good = [g for g, _ in factors if d/2 < g.degree() <= d-3 and isprime(g.degree())]
            if not good:
                continue
            g = good[0]
            x = nmod_poly([0, 1], p)
            inv = (x.pow_mod(p,g)-x).xgcd(g)[1]
            square = f.derivative().xgcd(f)[1]
            for i, poly in enumerate([f,g,f//g,inv,square]):
                rows.append(' '.join(map(str,[n,p,i,*poly.coeffs()])))
            print(n,p,sorted(k.degree() for k,_ in factors),flush=True)
            break
        else:
            raise ValueError(n)
    (path/'Group98.csv').write_text('\n'.join(rows)+'\n',encoding='ascii')

if __name__ == '__main__':
    generate()
