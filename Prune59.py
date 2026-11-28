from Bend59 import *
def prune(q,verbose=False):
  dom={a:set(nbr(a)) for a in q}
  def ok(a,x):
    ds=dom.copy();ds[a]={x}
    todo=[q[0]];seen=set(todo); cells=set(q)
    while todo:
      i=todo.pop()
      for p in ds[i]:
        for j in nbr(p):
          if retained(j):continue
          b=owner(j)
          if b in cells and b not in seen and j in ds[b]:seen.add(b);todo.append(b)
    return len(seen)==len(q)
  while True:
    new={a:{x for x in v if ok(a,x)} for a,v in dom.items()}
    if verbose: print([len(new[a]) for a in q])
    if not all(new.values()):return False
    if new==dom:return True
    dom=new
if __name__=='__main__':
 for item in candidates():
    if not prune(item[-1]):print('witness',item,flush=True);break
