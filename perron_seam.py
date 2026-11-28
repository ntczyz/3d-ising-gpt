"""Tilted triangular-layer bound and periodic rectangular seam test (floating diagnostics)."""
from math import cosh, log, sinh, tanh
import numpy as np
from scipy.optimize import minimize_scalar
from size_flow import apply_transfer, plane_weights, strip_interval


def seam_test(width, length, a, b):
    n = width*length
    weights = np.array(plane_weights(width,length,a,b),dtype=float)
    # DV has right eigenvector sqrt(D) v for symmetric sqrt(D) V sqrt(D).
    vec = np.ones_like(weights)
    for _ in range(300):
        nxt = apply_transfer(vec,weights,n,a,b)
        if np.ptp(nxt/vec)/(nxt/vec).min() < 1e-13:
            break
        vec = nxt/nxt.max()
    density = (vec/np.sqrt(weights))**2
    density /= density.sum()
    pair_density = np.kron(density,density)
    target = np.array(plane_weights(2*width,length,a,b),dtype=float)
    gate_squared = target / np.kron(weights,weights)
    small = strip_interval(width,length,a,b)
    large = strip_interval(2*width,length,a,b)
    trial_penalty = log(np.dot(pair_density,1/gate_squared))/(2*n)
    gate_log = 0.5*np.log(gate_squared)
    root = np.sqrt(target)
    prior = np.sqrt(pair_density)

    def tilted(theta):
        return prior*np.exp(theta*gate_log)

    def quotient(theta):
        u = tilted(theta)
        Au = apply_transfer(root*u,root,2*n,a,b)
        return np.dot(u,Au)/np.dot(u,u)

    opt = minimize_scalar(lambda theta: -log(quotient(theta)), bounds=(-1,3),method="bounded")
    # Use a trial sqrt(D_new)*z with positive integer z to recertify the
    # Rayleigh quotient over rational numbers. No large Perron vector enters.
    z = tilted(opt.x)/root
    zi = np.array([max(1,round(float(t)*2**100)) for t in z/z.max()],dtype=object)
    Di = np.array(plane_weights(2*width,length,a,b),dtype=object)
    Dz = Di*zi
    VDz = apply_transfer(Dz,1,2*n,a,b)
    num = np.dot(Dz,VDz)
    den = np.dot(zi,Dz)
    from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING
    with localcontext() as ctx:
        ctx.prec=45
        ctx.rounding=ROUND_CEILING
        shift=3*Decimal(a*b).ln().next_plus()/2
        ctx.rounding=ROUND_FLOOR
        cert=(Decimal(num).ln().next_minus()-Decimal(den).ln().next_plus())/(2*n)-shift
    print(f"{width}x{length} -> {2*width}x{length}:",
          f"U_small={float(small[0]):.10f}, U_large={float(large[0]):.10f},",
          f"raw lower~{float(small[0])-trial_penalty:.10f}, "
          f"theta={opt.x:.6f}, certified improved trial >= {cert}")

def trial_bound(K, h, cos_sum):
    # Isotropic triangular pressure derivative, integration on a midpoint grid.
    J = (log(cosh(3*h))-log(cosh(h)))/4
    dJ = (3*tanh(3*h)-tanh(h))/4
    logA = log(2*cosh(h))+J
    c,s = cosh(2*J),sinh(2*J)
    denominator = c**3+s**3-s*cos_sum
    derivative = 6*c*c*s+6*s*s*c-2*c*cos_sum
    energy = 0.5*np.mean(derivative/denominator)
    return logA + J*energy + (K-h)*(tanh(h)+dJ*(1+energy))


def triangular_test(K, grid):
    theta=(np.arange(grid)+0.5)*(2*np.pi/grid)
    modes=np.cos(theta[:,None])+np.cos(theta[None,:])+np.cos(theta[:,None]+theta[None,:])
    # Scan first because the trial pressure need not be unimodal.
    hs=np.linspace(0,1.8,91)
    vals=[trial_bound(K,h,modes) for h in hs]
    candidates=[(vals[0],hs[0]),(vals[-1],hs[-1])]
    for j in range(1,len(hs)-1):
        if vals[j] >= max(vals[j-1],vals[j+1]):
            opt=minimize_scalar(lambda z:-trial_bound(K,z,modes),
                                bounds=(hs[j-1],hs[j+1]),method="bounded")
            candidates.append((-opt.fun,opt.x))
    value,h=max(candidates)
    print(f"K={K:.9f}, grid={grid}, at h=K: {trial_bound(K,K,modes):.10f}, "
          f"at h={h:.8f}: {value:.10f}")


def triangular_certificate(order=27):
    """Enclose one trial lower bound using closed walks, without quadrature."""
    from collections import defaultdict
    from mpmath import iv
    iv.dps = 40
    trial_v = iv.mpf(5)/3  # exp(2h)
    x = iv.mpf(14)/9  # exp(2K)
    # M_k = integral X^k over normalized 2D Brillouin zone, with
    # X = cos(u)+cos(v)+cos(u+v). Only closed walks have nonzero integral.
    walks = {(0,0):1}
    moments = []
    for k in range(order+2):
        moments.append(iv.mpf(walks.get((0,0),0))/2**k)
        nxt = defaultdict(int)
        for (i,j), count in walks.items():
            for di,dj in ((1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1)):
                nxt[i+di,j+dj] += count
        walks = nxt
    def enclosure(v):
        z = v+1/v-1      # exp(4J)
        J, diff = iv.ln(z)/4, iv.ln(x/v)/2
        rt = iv.sqrt(z)
        c, s = (rt+1/rt)/2, (rt-1/rt)/2
        a, da = c**3+s**3, 6*c*s*(c+s)
        tau = (v-1)/(v+1)
        jp = (3*(v**3-1)/(v**3+1)-tau)/4
        log_a = iv.ln(v+1)-iv.ln(v)/2+J
    
        q = s/a
        assert 3*q < 1
        e = sum(q**k*(da*moments[k]-2*c*moments[k+1]) for k in range(order+1))/(2*a)
        tail = (da+6*c)/(2*a)*(3*q)**(order+1)/(1-3*q)
        energy = e+iv.mpf([-1,1])*tail
        log_series = sum(q**k*moments[k]/k for k in range(1,order+1))
        log_tail = (3*q)**(order+1)/((order+1)*(1-3*q))
        pressure = iv.ln(2)+(iv.ln(a)-log_series+iv.mpf([-1,1])*log_tail)/2
        return log_a,J,diff,tau,jp,energy,pressure
    log_a,J,diff,tau,jp,energy,_ = enclosure(trial_v)
    value = log_a+diff*(tau+jp)+(J+diff*jp)*energy
    print("closed-walk interval for the selected trial:", value)
    assert value > iv.mpf("0.7703")
    log_a,J,_,tau,_,energy,pressure = enclosure(x)
    log_cosh = iv.ln(x+1)-iv.ln(x)/2-iv.ln(2)
    activity = tau*tau*energy/3
    path_bound = (log_a+pressure)/2 + 3*log_cosh/2 + 3*iv.ln(1+19*activity)/19
    print("closed-walk interval for the path lower bound:", path_bound)
    assert path_bound > iv.mpf("0.7727142")

if __name__ == "__main__":
    triangular_certificate()
    for dims in [(2,3),(2,4),(3,3)]:
        seam_test(*dims,14,9)
    print('4x5 rectangular pressure upper:',strip_interval(4,5,14,9)[1])
    for K in (log(14/9)/2,log(2)/2):
        for grid in (128,256):
            triangular_test(K,grid)




