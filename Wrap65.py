"""Count actual cycles through pairs of black vertices on a periodic checkerboard."""
from itertools import combinations, product

def certify(n,m,profile):
    faces = list(product(range(n),range(m)))
    sizes = {p:profile(*p) for p in faces}
    assert min(sizes.values()) >= 0 and sum(sizes.values()) == n*m
    black_neighbors = []
    for (i,j),r in sizes.items():
        neighbors = {(i,j),((i+1)%n,j),(i,(j+1)%m),((i+1)%n,(j+1)%m)}
        black_neighbors.extend([neighbors]*r)
    assert all(sum(p in nb for nb in black_neighbors)==4 for p in faces)
    count = sum(len(set(combinations(sorted(a&b),2))) for a,b in combinations(black_neighbors,2))
    s = {p:r-1 for p,r in sizes.items()}
    penalty = 2*sum(t*t for t in s.values())
    for i,j in faces:
        penalty += (s[i,j]+s[(i+1)%n,j])**2+(s[i,j]+s[i,(j+1)%m])**2
    assert 2*(count-2*n*m) == penalty
    if any(s.values()):
        assert count-2*n*m >= 2*min(n,m)
    return count-2*n*m

if __name__=='__main__':
    for n,m in [(4,4),(4,6),(6,6)]:
        # Includes all ternary one-axis profiles in one orientation and mixed profiles.
        results = []
        for b in product((-1,0,1),repeat=m):
            results.append(certify(n,m,lambda i,j:1+(-1)**(i+j)*b[j]))
        results.append(certify(n,m,lambda i,j:1+(-1)**(i+j)*(int(i==0)-int(j==0))))
        assert min(x for x in results if x) == 2*min(n,m)
        print(n,m,len(results),min(x for x in results if x))
