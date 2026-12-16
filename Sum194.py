from Dyad194 import *
from collections import Counter
from time import perf_counter
def test(k,R=5):
 t=perf_counter()
 st=Counter({(initial(2*k),(4,)+j):1 for j in product((1,2,4),repeat=k-1)})
 for r in range(R):
    tab=Counter()
    h=Counter()
    for (stt,c),n in st.items():
        for b in product(range(8),repeat=k-1):
            e,g=bonds((0,)+b,c)
            if not visible(stt.rows,e):continue
            val=step(stt,e,True)
            if r==R-1:h[val]+=n
            else:
                tab[step(stt,e),g]+=n
    print(r,len(tab),sum(tab.values()),h,perf_counter()-t,flush=True)
    st=tab

if __name__=='__main__':
    test(4,5)
