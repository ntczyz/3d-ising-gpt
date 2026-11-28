from SeamTube26 import prism,iv
K=iv.mpf('0.221654626')
cases=[
    [(-3,-1),(-3,2),(-3,2),(-2,2)],
    [(-3,-1),(-4,2),(-3,2),(-2,2)],
    [(-4,-1),(-4,2),(-3,2),(-2,1)],
    [(-4,-1),(-4,2),(-3,2),(-2,1),(0,0)],
    [(-4,-1),(-4,2),(-3,1),(-2,1),(-1,0)],
]
for rows in cases:
    past=[(x,-d) for d,(l,r) in enumerate(rows) for x in range(l,r+1)]
    gain=prism(past+[(0,0)],K)-prism(past,K)
    print(len(past)+1,rows,gain,flush=True)
