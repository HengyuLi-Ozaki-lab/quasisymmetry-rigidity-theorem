"""BJ. Independent series solution with observations inside the annulus.

Restore the original coordinate scaling exactly, then orthogonalize the
sample rows in sequence. The analytic solve uses a weighted coefficient
Euclidean norm, not the closed rational generating function.
"""
from analytic_reference import (gp,O,Z,num,data,OUT,t,z,z0,H,w,dof,channels,B0,
          rmax,matrix,np,Q,mag,cholesky,lower,minnorm,load_inputs,projected,full,
          solve,eye,rs,q0,ceil,log)

d,Y=load_inputs()["P"]
rhs=-H[:,10:]@d
src=data(OUT/"blind801/shaped/summary.json")


def inputs(extra):
    r=matrix([num(k)/100 for k in extra])
    t0=r/rs[-1]
    x=(2*t0**2-1-t[0])/(1-t[0])
    obs=matrix([[w[i]*src["B1_T"][src["rhos"].index(u)][src["ms"].index(k)]/
              (B0*(u/rs[-1])**abs(k)) for u in r] for i,k in enumerate(channels)])
    return x,obs


def factor(extra,lam):
    lam=num(lam)
    u,y=inputs(extra)
    x=np.r_[u,z,z0,Z]
    a=full((len(x),ceil(100/log(float(lam/q0)))+20))
    a[:-1,0]=O;a[:-1,1]=x[:-1]/lam
    a[-1,1]=2/(1-t[0])/lam
    for j in range(2,a.shape[1]):
        a[:-1,j]=2*x[:-1]*a[:-1,j-1]/lam-a[:-1,j-2]/lam**2
        a[-1,j]=(2*z0*a[-1,j-1]+4*a[-2,j-1]/(1-t[0]))/lam-a[-1,j-2]/lam**2
    L=cholesky(a@a.T)
    return L,projected(L),y


def pair(extra,lam):
    L,C,y=factor(extra,lam)
    out=[]
    for values in [Y,0*Y]:
        A=np.hstack([v[:,-2:] for v in np.hsplit(C,7)])
        f=np.hstack([np.r_[lower(L[:-2,:-2],r),Z,Z] for r in np.hstack([y,values])])
        h,_=minnorm(A,rhs-C@f)
        out.append(gp.sqrt(mag(f)**2+mag(h)**2))
    return out


if __name__=="__main__":
    if not __debug__:raise RuntimeError("no -O")
    for extra in [(4,),(6,),(4,6)]:
        for ell in [Q(5,2),Q(4),Q(8)]:
            a,b=pair(extra,ell)
            print(extra,ell,"fit",float(a),"hide",float(b),"hide/fit",float(b/a))
