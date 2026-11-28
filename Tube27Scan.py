from Tube27 import *
def shape(cx,cy,sx,sy):
    pts=[(x,y) for y in range(-8,1) for x in range(-8,9) if (y,x)<(0,0)]
    return sorted(sorted(pts,key=lambda z: ((z[0]-cx)**2/sx**2+(z[1]-cy)**2/sy**2,z[1],z[0]))[:23])
if __name__=='__main__':
  observed={}
  for comp,params in [('x',(-1.6,-.4,1.,1.)),('y',(-.4,-.8,1.,1.)),('y',(-.3,-1.3,1.,1.)),('x',(-1.1,-.4,1.,1.)),('y',(-.3,-.8,1.15,1.)),('x',(-1.5,-.4,1.15,1.)),('y',(-.2,-.5,.85,1.)),('x',(-1.8,-.3,.9,1.)),('y',(-.4,-1.8,1.,1.)),('y',(.1,-1.65,1.,1.)),('y',(-.15,-1.3,.9,1.)),('y',(-.45,-1.5,1.2,1.)),('x',(-1.9,-.5,.8,1.)),('x',(-2.,-.6,1.,1.))]:
    p=shape(*params)
    if (comp,tuple(p)) in observed: continue
    if comp=='x': gain=prism(p+[(0,0)],'x')-prism(p,'old')
    else: gain=prism(p+[(0,0)],'xy')-prism(p+[(0,0)],'x')
    observed[comp,tuple(p)]=gain
    print('candidate',comp,params,p,gain,flush=True)

