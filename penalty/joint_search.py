"""BI. Numerical search for a finite list of zero-observation witnesses.

Uses the independent high-precision series evaluator. This file is optional
for replay. Boundary tests are done with rational enclosures by analytic_joint.
"""
from analytic_reference import *


d,obs=load_inputs()["P"]
rhs=-H[:,10:]@d


def candidate(deg,lam):
    a=polynomials(lam)[:,:deg+1]
    v=a[:12]
    G=projected(a)
    J=eye(deg+1)-v.T@solve(v@v.T,v)
    C=np.hstack([g@J for g in np.hsplit(G,7)])
    f=matrix(np.split(minnorm(C,rhs)[0],7))
    return f/matrix([num(lam)**j for j in range(deg+1)])


def size_curve(a,lam):
    return mag(a*matrix([num(lam)**j for j in range(a.shape[-1])]))


def weighted(lam,k,tau):
    a=polynomials(lam)
    D=a@a.T;first=a[:,:k];start=first@first.T
    return priced(D,start,tau)


def priced(D,start,tau):
    tau=num(tau)
    L=cholesky((D+start/tau)/(1+tau))
    C=projected(L)
    B=np.hstack([M[:,12:] for M in np.hsplit(C,7)])
    fix=np.hstack([np.r_[lower(L[:12,:12],u),Z,Z] for u in obs])
    y,res=minnorm(B,rhs-C@fix)
    return mag(fix)**2+mag(y)**2


def try_forced(lam,B,k=13):
    a=polynomials(lam)
    D=a@a.T;first=a[:,:k]
    E=first@first.T
    lo=0;opt=None
    for j in range(-90,50,3):
        tau=O*2**j
        price=priced(D,E,tau)
        bound=price-tau*B*B
        if bound>lo:lo,opt=bound,j
    return gp.sqrt(lo),opt


if __name__=="__main__":
    q=[1.73,1.9,2,2.25,2.4,2.5,2.75,3,3.25,3.5,4,6,8,12,16,24]
    table={lam:pair(lam,{"P":(d,obs)})["P"][2] for lam in q[1:]}
    q=q[1:]
    print('fit/hidden at lambda',q)
    basic=candidate(12,3)
    for deg in [12,13,14,15,16,17,18,19]:
        for lam in ([3] if deg==12 else [2,2.5,3,4,8]):
            cand=candidate(deg,lam)
            print(deg,lam,[round(float(table[l]/size_curve(cand,l)),3) for l in q],float(mag(cand[:,-1])))
    for lam in [1.9,2,2.25,2.5,2.75,3,3.25]:
        print('forcing lam',lam)
        for k in (13,14,15,16):
            v,j=try_forced(lam,size_curve(basic,lam),k)
            print(k,j,float(v/num(lam)**k))


def low_high(lam,L=16):
    a=polynomials(lam)[:,:13]
    u=a[:12]
    # Represent all samples and three rows. Sparse projection to 3 residual rows.
    inv=solve(u@u.T,eye(12))
    E=projected(a)
    v=np.hstack([b@u for b in obs@inv])
    T=eye(13)-u.T@inv@u
    B=np.hstack([g@T for g in np.hsplit(E,7)])
    f,mu=minnorm(B,rhs-E@v)
    F=f+v
    U=matrix(np.split(F-E.T@mu,7))@u.T@inv
    b=polynomials(L)[:,13:]*O*L**13
    add=np.hstack([part@b[:12] for part in U])
    slope=mag(projected(b).T@mu+add)/mag(F)
    return mag(F),slope


def prefix_data(L=8):
    # Project the low coefficients onto the known monic vanishing polynomial.
    # Work in Chebyshev coefficient units (no lambda weights here).
    a=polynomials(O*2)
    t=a[:,:13]*matrix([O*2**j for j in range(13)])
    N=t[:12,:12]
    LI=N.T@solve(N@N.T,eye(12))
    E=np.vstack([LI,full((1,12))])
    U=eye(13)[:,-1]-E@t[:12,-1]
    B=projected(t)
    kernels=np.vstack([g@U for g in np.hsplit(B,7)]).T
    A0=mag(minnorm(kernels,rhs)[0])
    hi=polynomials(L)[:,13:]*num(L)**13
    rows=[]
    for k in range(13):
        d=matrix([q0**(2*j) if j>=k else Z for j in range(13)])
        M=E-np.outer(U,(d*U)@E/((d*U)@U))
        corr=matrix([M@u for u in obs])
        h=rhs-B@corr.flatten()
        z,mu=minnorm(kernels,h)
        D=projected(hi-t@M@hi[:12])
        loss=mag(D.T@mu)/mag(z)
        rows.append([float(mag(z)/A0),float(loss/A0),float((mag(z)-2*A0)/loss)])
    return rows
