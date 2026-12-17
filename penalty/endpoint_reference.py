"""Independent BC numerical check by complex Cauchy integrals and full field-line quadrature.

No import from the equation generator, Boozer series, application or exact
factor routines. Read only the stated input rows, then the answer at the end.
All algebra is sampled on complex circles near zero. No equilibrium is solved.
"""
from pathlib import Path
from fractions import Fraction
import json
import numpy as np

HERE=Path(__file__).resolve().parent
CASES={"ITER01":(2.31744,1.36096,.367236,-3.87618,-.518292,62.5043,1.9346),
       "10MA":(1.62025238,.951473691,.257419106,-3.4748911,-.362359891,67.6093681,2.77188258)}


def gs(inp):
    h,a,c,e,q,l1,q1=inp
    l=-h-a-q
    d=.5*h-3*c-q
    f0=(3*c-h-12*e-l*h*h-q)/2-h*(l1+q1)/4
    g0=(d-2*f0-l*a*a-a*(l1+q1)/2)/12
    def curves(x,y):
        W=(h*x*x+a*y*y)/2+x*(c*x*x+d*y*y)+e*x**4+f0*x*x*y*y+g0*y**4
        Wx=x*(h+x*(3*c+4*e*x))+y*y*(d+2*f0*x)
        Wy=y*(a+2*d*x+2*f0*x*x+4*g0*y*y)
        return W,Wx,Wy,np.exp(l*W+l1*W**2/2),q+q1*W
    return curves


def cartesian_to_strength(inp,n,rad=.022,N=24,M=120):
    """Calculate all columns by quadrature at nonzero complex radius.

    First solve the exact polynomial level set along a ray. Integrate toroidal
    flux over the interior. Directly integrate the angular change of variables
    and the transformed Fourier moments. No inverse chart series is needed.
    """
    h,a=inp[:2]
    o=np.sqrt(h*a);z=rad*np.exp(2j*np.pi*np.arange(N)[:,None]/N)
    t=2*np.pi*np.arange(M)[None,:]/M
    e=(a/h)**.25
    X,Y=e*np.cos(t),-np.sin(t)/e
    G=gs(inp)
    u=z
    for _ in range(7):
        W,wx,wy,_,_=G(u*X,u*Y)
        u=u-(W-o*z*z/2)/(wx*X+wy*Y)
    x,y=u*X,u*Y
    R=1+x
    W,wx,wy,I,_=G(x,y)
    assert np.max(abs(2*W/o/z**2-1))<1.e-13
    v,w=np.polynomial.legendre.leggauss(10)
    area=sum(b*(1+c)/2*u**2*G(x*(1+c)/2,y*(1+c)/2)[3]/(1+x*(1+c)/2) for c,b in zip(v,w))
    r=z*np.sqrt((area/z**2).mean(axis=1,keepdims=True))
    L=R*(wx*X+wy*Y)/u
    Xp,Yp=-e*np.sin(t),-np.cos(t)/e
    up=-u*(wx*Xp+wy*Yp)/(wx*X+wy*Y)
    beta=I/R*(wy*(up*X+u*Xp)-wx*(up*Y+u*Yp))
    mean=lambda x:np.mean(x,axis=1,keepdims=True)
    iota=1/mean(1/L);Ipol=mean(beta)
    nuprime=(beta-Ipol*iota/L)/(I+iota*Ipol)
    jac=iota*(1/L+nuprime)
    def primitive(f):
        freq=np.fft.fftfreq(M,1/M)*1j
        r=np.fft.fft(f,axis=1)
        r[:,0]=0
        r[:,1:]/=freq[1:]
        a=np.fft.ifft(r,axis=1)
        return a-a[:,:1]
    angle=t+primitive(jac-1)
    kernel=I/R*np.sqrt(1+wx**2+wy**2)*np.exp(-1j*n*primitive(nuprime))*jac
    assert np.max(abs(mean(jac)-1))<1.e-13
    basis=[1,2*np.cos(angle),2j*np.sin(angle),1,2*np.cos(2*angle),2j*np.sin(2*angle),
           2*np.cos(angle),2j*np.sin(angle),2*np.cos(3*angle),2j*np.sin(3*angle)]
    def jet(f):
        return np.asarray([(f/z**k).mean(axis=0) for k in range(4)])
    reverse=np.linalg.inv(jet(np.hstack([r**k for k in range(4)])))
    T=np.zeros((12,12),complex)
    order=[a+b for a,b in mon(3)]
    kernel=np.stack([kernel*f for f in basis],axis=2)
    for j,(p,q) in enumerate(mon(3)):
        v=reverse@jet((kernel*(x**p*y**q)[:,:,None]).mean(axis=1))
        T[:10,j]=v[order,np.arange(10)]
    T[10,10]=1;T[11,11]=1j
    return T


def mon(d):
    return [(u,g-u) for g in range(d+1) for u in range(g+1)]


def independent(inp,n,H):
    """Evaluate the strain and pressure operators pointwise before coefficient extraction."""
    N=16
    z=.35*np.exp(2j*np.pi*np.arange(N)/N)
    x,y=np.meshgrid(z,z);x=x.ravel();y=y.ravel()
    R=1+x
    _,gx,gy,_,Q=gs(inp)(x,y)
    nn=len(R)
    m=np.stack([gy,np.ones_like(x),-gx],axis=-1)
    dw=np.stack([gx,0*x,gy],axis=-1)
    def take(a,d):
        t=np.fft.fft2(a.reshape(N,N),axes=(0,1))/nn
        return [t[j,i]/.35**(i+j) for i,j in mon(d)]
    def fit(v,b,p):
        if v is None:v=0*x
        if b is None:b=0*m
        if p is None:p=0*x
        return np.array(take(v,2)+take(b[:,0],3)+take(b[:,2],3)+take(b[:,1],3)+take(p,3))
    def mode(i,j):
        b=x**i*y**j
        return b,np.stack([i*b/x,1j*n*b/R,j*b/y],axis=1)
    def column(field,i,j):
        a,der=mode(i,j)
        u=np.zeros((nn,3,3),complex)
        betagrad=0*der;beta=v=0*x
        if field<3:
            u[:,field,:]=der
            if field==0:u[:,1,1]=a/R
            if field==1:u[:,0,1]=-a/R
        if field==3:betagrad,beta=der,a
        if field==4:v=a
        vol=R*(np.trace(u,axis1=1,axis2=2)+2*v)
        covector=R[:,None]*(np.einsum('ijk,ik->ij',u+u.transpose(0,2,1),m)+2*v[:,None]*m-(R*beta)[:,None]*dw)
        press=R*(np.sum(betagrad*m,axis=1)+2*R*Q*v)
        return fit(vol,covector,press)
    keys=[(k,i,j) for k in range(5) for i,j in mon(4 if k==1 else 3) if i+j or k not in [0,2]]
    keys +=[(0,0,0),(2,0,0)]
    M=np.stack([column(*col) for col in keys],axis=1)
    K=cartesian_to_strength(inp,n)
    B=np.hstack((np.zeros((3,43)),H@K))
    T,_,rank,_=np.linalg.lstsq(M.T,B.T,rcond=None)
    assert rank==46 and np.linalg.matrix_rank(M[:,:43])==43
    w=np.linalg.solve(H[:,[3,6,7]].T,[1,0,0])
    residual=np.max(abs(T.T@M-B))
    L=np.vstack((T.T,w@T.T))
    s2=[mode(*a)[0] for a in mon(2)]
    s3=[mode(*a)[0] for a in mon(3)]
    def press(t):
        h=fit(None,None,t);h[-4:]=0
        return h
    def vec(f,k):
        b=0*m;b[:,k]=f
        return fit(None,b,None)
    maps=[np.array(rows).T for rows in (
        [fit(r*R,None,None)+press(r*Q*R**2) for r in s2],
        [fit(r*R,None,None) for r in s2],
        [press(r*R**2) for r in s2],
        [fit(None,(R*r)[:,None]*m,None) for r in s3],
        [vec(r*R*m[:,a],k) for r in s3 for a in range(3) for k in range(3)],
        [vec(R*r,k) for k in range(3) for r in s3],
        [press(c*R*mode(i,j)[1][:,k]) for c in s2[1:] for i,j in mon(2) for k in range(3)]
    )]
    gv=np.stack([fit(None,(R**2*r)[:,None]*dw,None) for r in s2],axis=1)
    gains=[np.linalg.norm(np.linalg.lstsq(gv,g,rcond=None)[0],ord=1) for g in maps[3:6]]
    op=[[np.linalg.norm(mat@b,axis=0).max() for mat in (L[:3],L[3:])] for b in maps]
    # Use the same stated conservative constants. This tests the map assembly.
    normJ,normA,normV=1.06,1.2,1.25
    t=2*np.dot(gains,[1.2,1.12*2.1,.1*(1.2+1.12*2.1)])
    forced=[4*normJ*normV+2*1.106*normV**2,1.0+1/30,2*normJ,2*(normV**2+normA),
              4*normA+2*1.12,2*normA+2*1.12*2.1,t]
    D=H[:,-2:]
    return dict(left=np.column_stack((L,np.vstack((D,w@D)))),error=residual,
            best=np.array(forced)@op+6*np.array([np.linalg.norm(D),np.linalg.norm(w@D)]),
            gains=np.array(op),recovery=np.array(gains))


def run():
    rows=json.loads((HERE/"witness/algebra.json").read_text())
    answers={}
    num=lambda v:float(Fraction(v))
    for key,entry in rows.items():
        name,n=key.split("-")
        r=num(entry["e4"])**.25
        H=np.array([[sum(num(y)*r**j for j,y in enumerate(el)) for el in row] for row in entry["rows"]])
        answers[key]=independent(CASES[name],int(n),H),r
    saved=json.loads((HERE/"results/endpoints.json").read_text())["cases"]
    for k,(v,r) in answers.items():
        cert=saved[k]
        T=np.array([[sum((num(y)+1j*num(z))*r**j for j,(y,z) in enumerate(a)) for a in row]
                   for row in cert["left_and_drive"]])
        delta=lambda u,w:np.max(np.abs(u-np.array(w,dtype=float)))
        err=np.array([v["error"],np.max(abs(T-v["left"])),delta(v["gains"],cert["gains"]),
                     delta(v["recovery"],cert["t_recovery"]),delta(v["best"],cert["geometric_hi"])])
        print(k,"max differences: constraint, left, operator, t recovery, final constants",*err,flush=True)
        assert np.all(err<[2e-8,2e-8,2e-8,2e-9,2e-6])
    print("PASS BC independent Cauchy and flux quadratures")


if __name__=="__main__":
    if not __debug__:raise RuntimeError("no -O")
    run()
