"""Check exact-source finite tubes, path derivatives and the predicted quantum correction."""
from pathlib import Path
import json
import numpy as np
from scipy.linalg import eigh


def vacuum_matrices(n,edges):
    masks = [(1<<x)|(1<<y) for x,y in edges]
    states = {0}
    for m in masks:
        states |= {x^m for x in states}
    states = sorted(states)
    index = {x:i for i,x in enumerate(states)}
    num = np.array([x.bit_count()/2 for x in states])
    hop = np.zeros((len(states),len(states)))
    pair = np.zeros_like(hop)
    for i,x in enumerate(states):
        for m in masks:
            j = index[x^m]
            (hop if num[i]==num[j] else pair)[i,j] += 1
    return num,hop,pair


def audit(n,edges):
    num,hop,pair = vacuum_matrices(n,edges)
    total = hop+pair
    def quantum(s):
        ev,ps = eigh(s*total-np.diag(num),subset_by_index=[len(num)-1]*2)
        return ev[0],ps[:,0]

    def tube(d,k):
        # Direct Ising kernel, product of independent edge flips, without exponentiation.
        side = np.exp(-d*num/2)
        states = {0}
        masks = [(1<<i)|(1<<j) for i,j in edges]
        for m in masks:
            states |= {x^m for x in states}
        states = np.array(sorted(states))
        kernel = {0:1.}
        for m in masks:
            kernel = {x:np.cosh(k)*kernel.get(x,0)+np.sinh(k)*kernel.get(x^m,0)
                      for x in kernel.keys()|{y^m for y in kernel}}
        r = side[:,None]*np.array([[kernel[x^y] for y in states] for x in states])*side
        ev,ps = eigh(r,subset_by_index=[len(num)-1]*2)
        return np.log(ev[0]),ps[:,0]

    records = []
    for d,s in [(0.07,0.08),(0.25,0.2),(1.0,0.3),(3.0,0.075)]:
        k = s*d
        I = 2*np.arctan(np.sinh(d/2))
        pressure,x = tube(d,k)
        lo = quantum(s)[0]
        hi = quantum(k/I)[0]
        assert lo-2e-12 <= pressure/d <= hi+2e-12
        theta = (np.sinh(d/2)/(d/2)-1)/(np.cosh(d/2)-1)
        xy_end = eigh(-np.diag(num)+s*hop+s*np.cosh(d/2)*pair,eigvals_only=True,
                      subset_by_index=[len(num)-1]*2)[0]
        chord = (1-theta)*lo+theta*xy_end
        assert pressure/d <= chord+2e-12
        assert pressure/d-lo <= len(edges)*s*(2*np.sinh(d/2)/d-1)+2e-12
        rate = k/I/np.cosh(d/2)
        deriv = -np.dot(num,x*x)+rate*(x@hop@x+np.cosh(d/2)*(x@pair@x))
        eps = 5e-6
        def qpath(z):
            return tube(z,k/I*2*np.arctan(np.sinh(z/2)))[0]
        num_deriv = (qpath(d+eps)-qpath(d-eps))/(2*eps)
        assert abs(num_deriv-deriv)<1e-8
        records.append(dict(delta=d,K=k,quantum=lo/n,actual=pressure/(d*n),upper=hi/n,xy_upper=chord/n,
                            derivative_discrepancy=abs(deriv-num_deriv)))
    s = 0.1
    eg,g = quantum(s)
    target = s*(g@pair@g)/24/n
    quot = [(tube(d,s*d)[0]/d-eg)/(n*d**2) for d in (0.2,0.1,0.05)]
    assert abs(quot[-1]-target)<1e-3*target and min(quot)>0
    return dict(sites=n,edges=len(edges),vacuum_dimension=len(num),records=records,
                slope=s,predicted_quadratic_coefficient_per_site=target,
                observed_delta_02_01_005=quot)


def grid(h,w):
    return [(i*w+j,i*w+j+1) for i in range(h) for j in range(w-1)]+[
        (i*w+j,(i+1)*w+j) for i in range(h-1) for j in range(w)]


if __name__ == "__main__":
    cases = dict(dimer=(2,[(0,1)]),square=(4,grid(2,2)),strip_2x3=(6,grid(2,3)),
                 fork=(4,[(0,1),(0,2),(0,3)]),two_dimers_and_isolate=(5,[(0,1),(2,3)]))
    out = {name:audit(n,edges) for name,(n,edges) in cases.items()}
    Path(__file__).with_suffix(".json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
    for name,ans in out.items():
        print(name,ans["predicted_quadratic_coefficient_per_site"],ans["observed_delta_02_01_005"])
