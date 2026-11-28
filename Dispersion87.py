"""Compare the Fourier-resolved odd transfer band at equal adjacency energy."""
from Cubic85 import plane_series


def fourier_rows(d,degree):
    offsets = [(y,z) for y in range(degree+1) for z in range(y+1) if y+z<=degree]
    entries = plane_series(d,degree,offsets)
    rows = [[0]*(degree+1) for _ in range(2)]
    for y in range(-degree,degree+1):
        for z in range(-degree+abs(y),degree-abs(y)+1):
            v = entries[tuple(sorted((abs(y),abs(z)),reverse=True))]
            phases = ((-1)**(y%2),(1,0,-1,0)[(y+z)%4])
            for r,s in zip(rows,phases):
                for j,c in enumerate(v):
                    r[j] += s*c
    return rows


def quotient(a,b):
    assert b[0]==1
    v=[]
    for i,x in enumerate(a):
        v.append(x-sum(b[j]*v[i-j] for j in range(1,i+1)))
    return v


if __name__ == "__main__":
    previous = None
    for d in range(2,6):
        rows=fourier_rows(d,6)
        if previous:
            print(d-1,[quotient(a,b) for a,b in zip(rows,previous)],flush=True)
        previous=rows
