from Tiles189 import tiles,name,placements
from Block189 import transfer
from Excess189 import solve,profile,minimal_tail
from Physical189 import compute
from Build189 import save,labelled
from math import comb
def run():
    tags={}
    for term in (True,False):
        for t in tiles(term):
            tags[name(t)]={'tile':t,'placements':[sum(placements(r,t).values()) for r in range(1,6)],
                           'm1':labelled(transfer(t,1,1)[1])}
    cases={}
    for R in range(1,11):
        H=11 if R<=3 else (7 if R<=6 else 3)
        rows=solve(R,H)
        cases[R]=rows
        if R>1:assert rows[0][0]==-16*comb(2*R-2,R-1)//R
        print(R,rows[0][:2],sum(a[0] for a in rows),flush=True)
    grid=compute(4,9)
    for R in range(1,4):
        for r in range(R):
            t=tuple(2*int(j<R)+2*int(j==r) for j in range(4))
            for i in range(4-R):
                assert cases[R][r][i]==grid.get((1+2*i,)+t,0)
    for R in [1,2]:
        full=compute(R,15)
        for r in range(R):
            term=tuple(2+2*int(j==r) for j in range(R))
            for i in range(7-R):
                assert full.get((1+2*i,)+term,0)==cases[R][r][i]
    assert sum(row[0] for row in cases[2])==64
    assert sum(row[1] for row in cases[2])+sum(row[0] for row in cases[3])==2292
    save('Excess',dict(templates=tags,radii=cases))
if __name__=='__main__':
    if not __debug__:raise ValueError('assertions required')
    run()
