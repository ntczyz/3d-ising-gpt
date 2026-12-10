"""r=5 first-residue enumeration in QQ(zeta5) and an independent F_11 amplitude check."""
from collections import defaultdict
from itertools import combinations
from sympy import QQ
from FirstPoleTrees import next_level


def neighbors(tree):
    adj = defaultdict(set)
    for x,y in tree:
        adj[x].add(y)
        adj[y].add(x)
    return adj


def amplitude(tree, K, z):
    adj = neighbors(tree)
    def component(v, parent):
        return 1 + sum(component(c,v) for c in adj[v] if c != parent)
    answer = K.one
    for v in adj:
        if len(adj[v]) != 3:
            continue
        factor = -2*(K.one-z)
        for w in adj[v]:
            t = (component(w,v)+1)//2
            factor /= K.one-z**t
        answer *= factor
    return answer


def ordered_partitions_mod(tree, prime, z):
    """Sum (A.4) by subset DP; no factorization over trivalent vertices."""
    n = len(tree)
    points = {v:i for i,v in enumerate(sorted(neighbors(tree)))}
    edge_masks = [(1<<points[a])^(1<<points[b]) for a,b in tree]
    boundary = [0] * (1<<n)
    for b in range(1,1<<n):
        last = b & -b
        boundary[b] = boundary[b^last] ^ edge_masks[last.bit_length()-1]
    dp = [0] * (1<<n)
    for b in range(1,1<<n):
        previous = (b-1)&b
        value = 1
        while previous:
            value += dp[previous]
            previous = (previous-1)&b
        if b == (1<<n)-1:
            return value % prime
        d = pow(z,boundary[b].bit_count()//2,prime)
        dp[b] = value*d*pow((1-d)%prime,-1,prime) % prime


def full_transfer_test(X):
    """Full 512-state transfer on the induced graph, evaluated p-adically at q=14."""
    p, q, order = 11, 14, 18
    states = [s for s in range(1 << len(X)) if s.bit_count()%2 == 0]
    index = {s:i for i,s in enumerate(states)}
    E = [(1 << a)^(1 << b) for a,b in combinations(range(len(X)),2)
         if sum(abs(x-y) for x,y in zip(X[a],X[b])) == 1]
    shifts = [[index[s^e] for s in states] for e in E]
    d = [q**(s.bit_count()//2) for s in states]
    digits = 42
    # layers[h] is [t^h] v(11t). Each summand of order k is known to
    # at least digits-k digits; a resonant division loses at most one.
    layers = [[1]+[0]*(len(states)-1)]
    lam = [1]
    for n in range(1,order+1):
        mod = p**(digits-n+1)
        # Act on known lower layers with product_e(1+11t X_e).
        tmp = layers.copy()+[[0]*len(states)]
        for shift in shifts:
            for h in range(n,0,-1):
                old = tmp[h-1]
                tmp[h] = [(v+p*old[shift[i]])%mod for i,v in enumerate(tmp[h])]
        target = tmp[n]
        lam.append(target[0])
        new = [0]
        for i in range(1,len(states)):
            rhs = (d[i]*target[i]-sum(lam[k]*layers[n-k][i] for k in range(1,n)))%mod
            den = 1-d[i]
            lost = p if den%p == 0 else 1
            assert den%(p*p) != 0 and rhs%lost == 0
            new.append((rhs//lost)*pow(den//lost,-1,mod//lost)%(mod//lost))
        layers.append(new)
        if n<order:
            assert lam[n] % p**n == 0, (n, lam[n])
    assert lam[-1]%p**(order-1) == 0
    return (lam[-1]//p**(order-1))*((1-q**5)//p)%p


def main():
    K = QQ.cyclotomic_field(5)
    z = K.unit
    phi = K.one+z+z**(-1)
    a = K.convert(QQ(16,25))
    trees = {(((0,0),(1,0)),), (((0,0),(0,1)),)}
    for _ in range(4):
        trees = next_level(trees)
    groups = defaultdict(list)
    for tree in sorted(trees):
        groups[tuple(sorted(neighbors(tree)))].append(tree)
    diagonal = K.zero
    cross = K.zero
    for group in groups.values():
        forward = [amplitude(t,K,z) for t in group]
        reverse = [amplitude(t,K,z**(-1)) for t in group]
        for i,f in enumerate(forward):
            assert f in (a, a*phi)
            for j,b in enumerate(reverse):
                if i == j:
                    diagonal += f*b
                else:
                    cross += f*b
    assert diagonal == a**2*(344+28*phi**2)
    assert cross == 16*a**2
    print("diagonal, cross, total in QQ(zeta5):",
          [K.to_sympy(x) for x in (diagonal,cross,diagonal+cross)])
    X = min(X for X,g in groups.items() if len(g)==2)
    print("lex-first double support:",X)
    group = groups[X]
    for t in group:
        print("tree:",t)
        assert ordered_partitions_mod(t,11,3) == (16*pow(25,-1,11))%11
        assert ordered_partitions_mod(t,11,4) == (16*pow(25,-1,11))%11
    print("at both primitive fifth roots 3 and 4 in F_11: two amplitudes = 9 each")
    direct = full_transfer_test(X)
    print("all-edge 512-state transfer on double support, normalized degree-18 residue mod 11:",direct)
    assert direct == (9+9)**2 % 11 == 5
    comb = next(t for t in sorted(trees) if amplitude(t,K,z) == a*phi)
    assert ordered_partitions_mod(comb,11,3) == (16*pow(25,-1,11)*(1+3+4))%11
    print("fork amplitude at 3 in F_11:",ordered_partitions_mod(comb,11,3))


if __name__ == "__main__":
    main()
