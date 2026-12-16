"""Independent finite checks only. No lattice coefficients generated here."""
from pathlib import Path
from math import comb
import json

root = Path(__file__).resolve().parents[1]
source = json.loads((root/"CompactLong190.json").read_text("utf-8"))
c = source["independent_3d"]
assert c[0] == 1
E = [0]
for i, v in enumerate(c):
    q = 3 * (v - int(i == 0))
    assert q % 4 == 0
    E.append(E[-1] + q//4)
print("degree, [z^degree] zH/4, mod2, (A^2 + A) mod2, [z^degree] z^4/(1+z)^6 mod2")
for i, v in enumerate(E):
    left = (v + (E[i//2] if i%2 == 0 else 0)) % 2
    right = comb(2*i+1, 5) % 2
    assert left == right
    print(2*i, v, v%2, left, right, sep=", ")
