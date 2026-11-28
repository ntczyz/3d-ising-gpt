from Wall61 import cut, branch


def diagrams(rows, cols):
    n = rows*cols
    edges = [(i,i+1) for i in range(n) if i%cols+1<cols]+[(i,i+cols) for i in range(n-cols)]
    levels = [cut(s,edges) for s in range(1<<n)]
    groups = {e:[s for s,k in enumerate(levels) if k==e] for e in range(2,7)}
    two = groups[2]
    corner = sum(s.bit_count()==1 for s in two)
    single = sum(2*s.bit_count()+e==6 for s,e in enumerate(levels))
    def nested(a,b):
        return a & b == a
    pair = sum(nested(a,b) for j in (2,3,4) for a in groups[j] for b in groups[6-j])
    triple = sum(sum(nested(a,b) for a in two)*sum(nested(b,c) for c in two) for b in two)
    over = sum((a&~b).bit_count()==1 for a in two for b in two)
    edge_masks = {(1<<i) | (1<<j) for i,j in edges}
    contacts = sum((a & ~b) in edge_masks for a in two for b in two)
    mixed = sum((a & ~b) in edge_masks for i,j in ((2,3),(3,2))
                for a in groups[i] for b in groups[j])
    mono = len(groups[6])+pair+triple
    subtract = single+2*corner+2*corner*len(two)
    plus, minus = (branch(levels,n,sign,n+6) for sign in (1,-1))
    assert plus[-1]-minus[-1] == 2*(mono+over-subtract)
    return mono, over, subtract, mono+over-subtract, contacts, mixed

if __name__=='__main__':
    for dims in [(2,3),(2,4),(3,3),(3,4)]:
        print(dims, diagrams(*dims))
