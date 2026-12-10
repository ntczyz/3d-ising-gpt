"""One physical two-particle hop from the matching cap, with or without exchange."""
from itertools import combinations
from pathlib import Path
import json


def moments(width, height):
    sites = [(x, y) for x in range(width) for y in range(height)]
    neighbors = {v: [] for v in sites}
    for u, v in combinations(sites, 2):
        if abs(u[0]-v[0]) + abs(u[1]-v[1]) == 1:
            neighbors[u].append(v)
            neighbors[v].append(u)

    def hopping(x, y):
        return 1 if x[1] == y[1] else (-1)**x[0]

    def cap(x, y):
        axis = 1 if x[1] == y[1] else -1
        return hopping(x, y) * (-1)**sum(x) * axis

    true = trial = 0
    for u, v in combinations(sites, 2):
        common = set(neighbors[u]).intersection(neighbors[v])
        unsigned = 2*len(common)
        fermionic = sum(hopping(u,x)*cap(x,v) + cap(u,x)*hopping(v,x) for x in common)
        true += unsigned**2
        trial += fermionic**2
    diag = 32*(width-1)*(height-1)
    axial = 4*(max(width-2,0)*height + max(height-2,0)*width)
    assert (true, trial) == (diag+axial, diag)
    return true, trial


if __name__ == "__main__":
    data = {f"{a}x{b}": moments(a,b) for a in range(1,11) for b in range(1,11)}
    Path(__file__).with_suffix(".json").write_text(json.dumps(data, indent=2)+"\n")
    print("100 rectangles checked; 10x10 physical and trial squared norms", data["10x10"])
