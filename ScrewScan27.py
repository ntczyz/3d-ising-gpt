from itertools import combinations
from math import gcd,sqrt
import numpy as np
Y,Z=np.meshgrid(np.arange(-35,36),np.arange(-35,36))
def cost(a,b,c):
    z=(b*Y+c*Z)
    h=(z%a==0)&((Y!=0)|(Z!=0))
    rr=((z[h]/a)**2+Y[h]**2+Z[h]**2)
    return sum(rr**-1.5), min(rr)
if __name__=='__main__':
    for c in range(19,26):
        rows=sorted((cost(a,b,c),a,b,c) for a,b in combinations(range(1,c),2) if gcd(gcd(a,b),c)==1)
        print(rows[:3])
