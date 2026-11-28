import numpy as np

def spectrum(x,y,w):
    den=1+x*x*y*y;g=np.array([x*(1+y*y),y*(1+x*x),2*x*y])/den
    k=(x*x+y*y)/den; h=1-k
    C=(1+k)*np.eye(3)+2*np.array([[0,g[2],g[1]],[g[2],0,g[0]],[g[1],g[0],0]])-2*np.outer(g,g)
    rho=np.linalg.eigvalsh(C)[-1]
    H=np.zeros((5,5));H[:3,:3]=C;H[3,4]=H[4,3]=-h
    q=np.r_[np.sqrt(2)*g,1/w,w]
    vals=np.linalg.eigvalsh(H+np.outer(q,q))
    assert min(abs(vals-h))<1e-9
    return rho,w*w*vals[-1],vals[-2]/vals[-1],(vals[-2]/vals[-1])/w**2
if __name__=='__main__':
    for w in [0.10,0.22,0.4,0.7,0.9]:
        print(w,*spectrum(0.22,0.22,w))
