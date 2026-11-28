"""Cross-check the merged colour automata with the physical, simultaneous, unreduced
column enumerator from round 35. The exact coefficient kernel is shared."""
from pathlib import Path
from multiprocessing import Pool
import json,time
import ExactRows37 as engine
from Jet37 import families
from LocalFeedback35 import build,colour
from Column37 import trim

def rawjoin(a,b):
    rows,t=build(a,b)
    if colour.cache_info().currsize>20000: colour.cache_clear()
    rows=[[(h,j,v) for j,h,v in r] for r in rows]
    return trim(rows,set() if t is None else {t},0)
def one(job):
    engine.join=rawjoin
    return engine.specialize(job,n=33)
if __name__=='__main__':
    import sys
    tic=time.perf_counter();rows=[[0]*(i+1) for i in range(34)]
    total=0;edges=0;maxb=0
    with Pool(int(sys.argv[1]) if len(sys.argv)>1 else 6) as pool:
        for k,(dat,n,m,b,_) in enumerate(pool.imap_unordered(one,families(),chunksize=2),1):
            for i,row in enumerate(dat):
                for j,v in enumerate(row):rows[i][j]+=v
            total+=n;edges+=m;maxb=max(maxb,b)
            if k%300==0:print(k,total,edges,round(time.perf_counter()-tic,1),flush=True)
    assert rows==json.loads(Path('ExactRows37.json').read_text())['rows']
    print('all 595 coefficients agree',total,edges,maxb,flush=True)

