"""Independent integer checks on actual transverse edges and translated four-site walks."""
from collections import Counter
from itertools import combinations
from fractions import Fraction
from math import comb
from pathlib import Path
import json


def finite_checks(edges):
    """Compare the independently enumerated pieces on every four-source set."""
    sites = sorted({v for edge in edges for v in edge})
    edges = [sum(1 << sites.index(v) for v in e) for e in edges]
    caps = [Counter() for _ in range(4)]
    stars = Counter()
    for j in (1,2,3):
        for subset in combinations(edges,j):
            boundary = 0
            for e in subset:
                boundary ^= e
            caps[j][boundary] += 1
            if j == 3 and subset[0] & subset[1] & subset[2]:
                stars[boundary] += 1
    def B(num, dest, src):
        return sum(ways * caps[num][dest ^ p] for p,ways in src.items())
    evec = {p:m for p,m in caps[1].items() if p.bit_count() == 2}
    paths = {p:m for p,m in caps[2].items() if p.bit_count() == 2}
    matches = {p:m for p,m in caps[2].items() if p.bit_count() == 4}
    A2e = {sum(1<<v for v in q):0 for q in combinations(range(len(sites)),2)}
    for p in A2e:
        A2e[p] = B(1,p,evec)
        assert A2e[p] == 2*paths.get(p,0)
    for ss in combinations(range(len(sites)),4):
        q = sum(1 << v for v in ss)
        g4 = (4*caps[3][q] - 2*(B(1,q,paths)+B(2,q,evec)) +
              B(1,q,A2e) + B(1,q,matches))
        assert g4 == -2*stars[q]
    return sum(s*s for s in stars.values())


def translated(q):
    a, b = min(x for x,y in q), min(y for x,y in q)
    return tuple(sorted((x-a,y-b) for x,y in q))


def grid_moments(max_half):
    """Translation-normalized adjacency is symmetric, so use squared half-walks."""
    directions = [(1,0),(-1,0),(0,1),(0,-1)]
    s = Counter(translated(((0,0),)+q) for q in combinations(directions,3))
    results = []
    for j in range(max_half+1):
        moment = sum(v*v for v in s.values())
        assert moment % 4 == 0
        results.append(moment // 4)
        if j == max_half:
            break
        nxt = Counter()
        for q,count in s.items():
            for i,(x,y) in enumerate(q):
                for a,b in directions:
                    outside = x+a,y+b
                    if outside not in q:
                        nxt[translated(q[:i] + (outside,) + q[i+1:])] += count
        s = nxt
    return results


def archived_coefficients():
    root = Path(__file__).parent
    rows = json.loads((root/"CyclotomicJet134-order6.json").read_text())["rows"]
    rows.extend(json.loads((root/("Reciprocal135_R"+s+".json")).read_text())
                for s in ("07","16","25","34"))
    def term(poly):
        for k in range(len(poly)):
            value = sum(comb(j,k)*(-1)**(j-k)*int(poly[j]) for j in range(k,len(poly)))
            if value:
                return k, value
        raise ValueError("zero polynomial")
    result = []
    for grade in range(3,8):
        depth = 2*grade-5
        total = Fraction(0)
        for row in rows:
            if row["j"]+row["k"] == grade:
                m,x = term(row["numerator"])
                n,y = term(row["denominator"])
                assert n-m <= depth
                if n-m == depth:
                    total += (1+int(row["j"]!=row["k"]))*2**depth*Fraction(x,y)
        assert total.denominator == 1
        result.append(int(total))
    return result


def main():
    def rect(a,b):
        return [(i,i+1) for i in range(a*b) if (i+1)%a]+[(i,i+a) for i in range(a*(b-1))]
    graphs = {"path5":rect(5,1),"square":rect(2,2),"square3x3":rect(3,3),
              "complete4":list(combinations(range(4),2))}
    graphs["two_squares3x2"] = rect(3,2) + [(a+6,b+6) for a,b in rect(3,2)]
    checks = {name:finite_checks(edges) for name,edges in graphs.items()}
    walks = grid_moments(5)
    archived = archived_coefficients()
    assert walks[:len(archived)] == archived
    cert = dict(finite_star_support_square_sum=checks, highest_poles=walks, independent_archived=archived)
    print(cert)
    Path(__file__).with_suffix(".json").write_text(json.dumps(cert,indent=2)+"\n")


if __name__ == "__main__":
    main()
