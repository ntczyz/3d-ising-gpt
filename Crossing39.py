"""Products of raw Walsh amplitudes for the cyclic face 0,1,4,3."""
import Collective39 as model

def product(a,b):
    return [sum(a[j]*b[k-j] for j in range(k+1)) for k in range(len(a))]

def defect(state,sites):
    a,b,c,d = sites
    def pair(i,j,k,l):
        return product(state[(1<<i)|(1<<j)],state[(1<<k)|(1<<l)])
    return [w-x+y-z for w,x,y,z in zip(
        product(state[0],state[model.mask(sites)]),
        pair(a,b,c,d),pair(a,c,b,d),pair(a,d,b,c))]

if __name__=='__main__':
    model.D=20
    state=[[int(i==k==0) for k in range(model.D+1)] for i in range(model.M)]
    for n in range(1,12):
        state=model.transfer(state)
        d=defect(state,(0,1,4,3))
        print(n,[(k,v) for k,v in enumerate(d) if v][:3])
