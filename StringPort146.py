"""Compare a 2W one-particle strip with the original 2**W spin transfer."""
from functools import cache
from itertools import product
import json
from pathlib import Path
import numpy as np
from scipy.linalg import eigh


def majorana_modes(t, v):
    width = len(v)
    sig = np.tile([1., -1.], width)

    def gate(i, j, k):
        g = np.eye(2*width)
        c, s = np.cosh(2*k), np.sinh(2*k)
        g[i, i] = g[j, j] = c
        g[i, j], g[j, i] = sig[j]*s, -sig[i]*s
        return g

    h, a = np.eye(2*width), np.eye(2*width)
    for j, x in enumerate(t):
        h = h @ gate(2*j+1, 2*j+2, np.arctanh(x)/2)
    for j, x in enumerate(v):
        a = a @ gate(2*j, 2*j+1, -np.log(x)/2)
    ev, u = eigh(h @ a @ h)
    assert ev[width-1] < 1 < ev[width]
    return ev[:width], u[:, :width], sig


def pfaffian(k):
    @cache
    def rec(s):
        if not s:
            return 1.
        return sum((-1)**(j-1)*k[s[0], s[j]]*rec(s[1:j]+s[j+1:])
                   for j in range(1, len(s)))
    return rec(tuple(range(len(k))))


def four_port(modes, d, times):
    ev, u, sig = modes
    marks = [(time, a) for time in times for a in range(2*d-1)]
    k = np.zeros((len(marks), len(marks)))
    for j, (tj, aj) in enumerate(marks):
        for i, (ti, ai) in enumerate(marks[:j]):
            k[i, j] = 2*sig[ai]*np.sum(u[ai, :]*u[aj, :]*ev**(tj-ti))
    return float(pfaffian(k))


def true_spin_transfer(t, v):
    spins = np.array(list(product([1., -1.], repeat=len(v))))
    h = np.prod(1+np.asarray(t)*spins[:, :-1]*spins[:, 1:], axis=1)**.5
    vert = np.prod(1+np.asarray(v)*spins[:, None, :]*spins[None, :, :], axis=2)
    ev, u = eigh(h[:, None]*vert*h[None, :])
    return ev/ev[-1], u, spins


def spin_moment(state, d, times):
    ev, u, spins = state
    psi = u[:, -1]
    for i, ti in enumerate(times):
        if i:
            psi = u @ ((ev**(ti-times[i-1]))*(u.T @ psi))
        psi = spins[:, d-1]*psi
    return float(u[:, -1] @ psi)


def main():
    rows = []
    for w, t, v in [(3, [109/500]*2, [109/500]*3),
                    (4, [.14, .36, .25], [.21, .39, .41, .31]),
                    (7, [109/500]*6, [109/500]*7)]:
        modes = majorana_modes(t, v)
        original = true_spin_transfer(t, v)
        for times in [(0, 1, 2, 3), (0, 1, 4, 6), (0, 2, 2, 4)]:
            for d in [1, 2]:
                a = four_port(modes, d, times)
                b = spin_moment(original, d, times)
                pair = lambda s, r: spin_moment(original, d, [s, r])
                i, j, k, l = times
                naive = pair(i, j)*pair(k, l)-pair(i, k)*pair(j, l)+pair(i, l)*pair(j, k)
                assert abs(a-b) < 1e-11
                rows.append(dict(width=w, depth=d, times=times, pf=a, spin=b, defect=b-naive))
    Path(__file__).with_suffix('.json').write_text(json.dumps(rows, indent=2)+'\n', encoding='utf8')
    print(rows[:2])
    print("worst absolute error", max(abs(x["pf"]-x["spin"]) for x in rows))


if __name__ == '__main__':
    main()
