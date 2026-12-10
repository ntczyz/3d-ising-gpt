"""Independent path, first-return and elliptic coefficient checks at t=0."""
from collections import defaultdict
from math import comb
from pathlib import Path
import json


def square_tests(limit=48):
    offsets = ((1,0),(-1,0),(0,1),(0,-1))
    state = {d:1 for d in offsets}
    moments = []
    for n in range(limit+1):
        twice = sum(state.get(d,0) for d in offsets)
        assert twice % 2 == 0
        moments.append(twice//2)
        new = defaultdict(int)
        for (x,y),val in state.items():
            for dx,dy in offsets:
                endpoint = x+dx,y+dy
                if endpoint != (0,0):
                    new[endpoint] += 2*val
        state = new
    walks = [0 if n%2 else 4**(n//2)*comb(n,n//2)**2 for n in range(limit+3)]
    for n in range(2,limit+3):
        assert walks[n] == 8*sum(moments[k]*walks[n-2-k] for k in range(n-1))
    assert moments[:5] == [2,0,40,0,1408]
    return moments


if __name__ == "__main__":
    result = square_tests()
    Path(__file__).with_suffix(".json").write_text(json.dumps(result)+"\n",encoding="utf-8")
    print("checked", len(result), "punctured square-lattice coefficients")
