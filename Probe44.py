"""Cross-check the directional tenth-order evaluation against the earlier rigorous bound."""
from mpmath import iv
from Animals44 import coefficients,F
iv.dps=40
r=F(25,39);c=coefficients(r,10)
K=iv.log(iv.mpf(39)/25)/2
K0=iv.mpf('0.221654626')
physical=3*K+sum(iv.mpf(v.numerator)/v.denominator*(iv.mpf(25)/39)**i for i,v in enumerate(c))
# p'(K)>=3 tanh(K) by GKS, or by the nonnegative even-subgraph expansion.
cosh=lambda z: (iv.exp(z)+iv.exp(-z))/2
lower=iv.mpf('0.77737195136818')+3*(iv.log(cosh(K))-iv.log(cosh(K0)))
assert lower-physical>iv.mpf('.00078')
print('truncated p',physical,'bulk lower',lower,'lower minus truncated',lower-physical)

