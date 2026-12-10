"""Connected coefficients of the minimum transverse degree, for all slab heights."""
from collections import Counter
from fractions import Fraction
from functools import cache
from pathlib import Path
import json


@cache
def log_face(a,b,k):
    edges = [(i,i+1) for i in range(a*b) if (i+1)%a]
    edges += [(i,i+a) for i in range(a*(b-1))]
    match = [Counter() for _ in range(k+1)]
    match[0][0] = 1
    for i,j in edges:
        pair = (1<<i)|(1<<j)
        for grade in range(k,0,-1):
            for support,ways in match[grade-1].items():
                if not support & pair:
                    match[grade][support|pair] += ways
    unit = [sum(m*m for m in table.values()) for table in match]
    logder = [0]
    for n in range(1,k+1):
        logder.append(n*unit[n]-sum(logder[j]*unit[n-j] for j in range(1,n)))
    return Fraction(logder[k],k)


def bulk(k):
    return log_face(k+1,k+1,k)-2*log_face(k,k+1,k)+log_face(k,k,k)


if __name__ == "__main__":
    results = [bulk(k) for k in range(1,5)]
    assert results[:2] == [2,-5]
    print([str(i) for i in results])
    Path(__file__).with_suffix(".json").write_text(json.dumps([str(i) for i in results])+"\n")
