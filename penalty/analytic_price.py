"""BF. No-order-cutoff prices for signed samples off the axis.

A scalar Chebyshev kernel and its first derivatives reduce the joint problem
to rational nodal Gram matrices plus three rows in a quartic field. Arbitrary
accuracy in a trial regularization is not assumed. A single admissible rational
trial yields both certificates. See the paper, Sections 5 to 7 for hypotheses and definitions.
"""
import argparse
from functools import lru_cache
import json
from math import isqrt
from pathlib import Path
import mpmath as mp
try:
    from gmpy2 import mpq as F
except ImportError:
    from fractions import Fraction as F
from paths import OUT,HERE,DATA,sha,read,write
from rigorous import Q,ONE,ZERO,require,outward,up_sqrt,exact
from tube import I,SOURCE,IDX,det,dot,size
from witness.poles import enclosure
from conventions import FMT,CHANNELS,W,ARMS,SCALE,BASE

LOCK_NOTE="47e4157e6ce52601227dcb0b37f07d03c54eb4388acfe837d4615a93593f193f"  # historical metadata only, FORECAST_2026-12-16_BF
DEST=OUT/"annulus"
TARGET=DEST/"kernel.json"
RHO=[Q(i,100) for i in range(8,31,2)]
DIG=68
FACT=10**DIG


def f(x):
    return F(x.numerator,x.denominator) if isinstance(x,Q) else F(x)


def rat(x):return Q(int(x.numerator),int(x.denominator))


def interval(v):
    """Outward rounding, including huge rational intermediate determinants."""
    a,b=(v.a,v.b) if isinstance(v,I) else (v,v)
    return I(Q(int(a*FACT//1),FACT),Q(-int(-b*FACT//1),FACT))


def sqrtlo(a):
    require(a>=0,"negative root")
    return Q(isqrt(int(a*FACT**2)),FACT)


def sqrt(z):
    require(z.b>=0,"negative square")
    return I(sqrtlo(max(z.a,ZERO)),up_sqrt(z.b,DIG))


def div(u,v):
    require(v.a>0,"uncertain denominator")
    return interval(u*I(1/v.b,1/v.a))


def bounds(v,d=24):return [outward(v.a,False,d),outward(v.b,True,d)]


def sq(v):
    return I(ZERO if v.sign()==0 else min(v.a**2,v.b**2),size(v)**2)


def name_input(code):
    b=exact(BASE)
    if code=="target":
        src=OUT/"fixed7.proof.json"
        axis=[d*Q(1,100)/b["R_ax"] for d in exact(src)["d"]]
        z=[[ZERO]*7 for _ in RHO];factor=1
    else:
        folder,factor=ARMS[code]
        src=OUT/folder/"summary.json"
        doc=exact(src)
        axis=[d*factor/b["R_ax"] for d in doc["final"]["axis_m"]]
        loc=[doc["ms"].index(m) for m in CHANNELS]
        z=[[doc["B1_T"][doc["rhos"].index(t)][j]*factor/b["B_ax"] for j in loc] for t in RHO]
    return dict(case="ITER01-3",convention=FMT,R_axis_m=str(b["R_ax"]),B_axis_T=str(b["B_ax"]),
                source=sha(src),background=b["source_sha256"],scale=str(SCALE),rho=list(map(str,RHO)),factor=factor,
                r=[str(t*SCALE) for t in RHO],axis=list(map(str,axis)),
                observations=[list(map(str,row)) for row in z],kind="zero samples" if code=="target" else "numerical")


class Pair:
    """Bilinear first jet in the two kernel arguments u, v."""
    def __init__(self,b,x=0,y=0,w=0):
        self.b,self.x,self.y,self.w=map(f,(b,x,y,w))
    def __add__(self,v):
        if not isinstance(v,Pair):return Pair(self.b+v,self.x,self.y,self.w)
        return Pair(self.b+v.b,self.x+v.x,self.y+v.y,self.w+v.w)
    __radd__=__add__
    def __neg__(self):return Pair(-self.b,-self.x,-self.y,-self.w)
    def __sub__(self,v):return self+-v
    def __rsub__(self,v):return v+-self
    def __mul__(self,v):
        if not isinstance(v,Pair):return Pair(self.b*v,self.x*v,self.y*v,self.w*v)
        return Pair(self.b*v.b,self.x*v.b+self.b*v.x,self.y*v.b+self.b*v.y,
               self.w*v.b+self.b*v.w+self.x*v.y+self.y*v.x)
    __rmul__=__mul__
    def inv(self):
        r=F(1)/self.b
        return Pair(r,-r*r*self.x,-r*r*self.y,2*r**3*self.x*self.y-r*r*self.w)


def kernel(x,y,s):
    # 1 + sum s^j T_j(x) T_j(y). Real on the extrapolation interval.
    z=(1-x*x)*(1-y*y)
    h=1+s*s-2*x*y*s
    num=(1-x*y*s)*h-2*z*s*s
    den=h*h-4*z*s*s
    return num*den.inv() if isinstance(den,Pair) else num/den


def inverse(M):
    n=len(M)
    v=[row+[F(int(i==j)) for j in range(n)] for i,row in enumerate(M)]
    for j in range(n):
        a=v[j][j]
        require(a>0,"nonpositive Gram or repeated node")
        v[j]=[x/a for x in v[j]]
        for i in range(n):
            if i!=j:
                t=v[i][j]
                if t:v[i]=[x-t*y for x,y in zip(v[i],v[j],strict=True)]
    return [r[n:] for r in v]


def fd(a,b):return sum((u*v for u,v in zip(a,b,strict=True)),F(0))


def imat(A,x):return [interval(dot(a,x)) for a in A]


def solve3(S,g):
    d=det(S)
    require(d.a>0,"uncertain rank")
    return [div(det([v[:j]+[b]+v[j+1:] for v,b in zip(S,g,strict=True)]),d) for j in range(3)]


def parse(x):
    require(type(x) in (int,str,Q),"provide decimal or fraction")
    return Q(x)


def validate(doc,lam):
    require(doc["convention"]==FMT and doc["case"] in read(SOURCE),"convention or case")
    r=tuple(map(parse,doc["r"]))
    d=list(map(parse,doc["axis"]))
    b=[list(map(parse,v)) for v in doc["observations"]]
    require(len(r)>=2 and list(r)==sorted(set(r)) and 0<r[0]<r[-1]<=1 and
            len(r)==len(b) and all(len(v)==7 for v in b) and len(d)==2,"signed data")
    require(lam>(r[-1]+r[0])/(r[-1]-r[0]),"ellipse does not contain the axis")
    return r,d,b


@lru_cache(maxsize=32)
def design(r,lam,name):
    raw=read(SOURCE)[name]
    eq=[[interval(t) for t in row] for row in enclosure(raw)]
    k=[f(u/r[-1]) for u in r]
    z=[t*t for t in k]
    B=2/(1-z[0])
    x0=1-B
    x=[x0+t*B for t in z]
    require(x[0]==-1 and x[-1]==1,"support")
    q=1/f(lam)**2
    a=kernel(Pair(x0,B),Pair(x0,0,B),q)
    require(a.x==a.y,"kernel derivative")
    base=[[a.b,a.x],[a.y,a.w]]
    K=[[kernel(v,u,q) for v in x] for u in x]
    T=[kernel(Pair(x0,B),u,q) for u in x]
    Z=[[t.b for t in T],[t.x for t in T]]
    V=[]
    for mode in CHANNELS:
        col=[(i,p) for i,(p,m) in enumerate(IDX) if mode==m]
        V.append([[interval(row[i]*(1/r[-1]**p)) for i,p in col] for row in eq])
    w=[(z[min(i+1,len(z)-1)]-z[max(i-1,0)])/(2*(1-z[0])) for i in range(len(z))]
    require(sum(w)==1 and min(w)>0,"flux weights")
    return dict(k=k,n=len(k),Z=Z,base=base,K=K,C=V,D=[v[-2:] for v in eq],
                weights=w,x=x,q=q,x0=x0,B=B)


def schur(base,Z,T):
    J=[[base[i][j]-fd(u,v) for j,v in enumerate(Z)] for i,u in enumerate(T)]
    require(J[0][0]>0 and J[0][1]==J[1][0] and J[0][0]*J[1][1]>J[0][1]**2,"Schur positivity")
    return J


def combination(C,J):
    m=len(C[0])
    k=[[interval(t) for t in row[:m]] for row in J[:m]]
    return [[interval(dot(imat(k,a),b)) for b in C] for a in C]


def build_S(D,Js):
    blocks=[combination(c,a) for c,a in zip(D["C"],Js,strict=True)]
    return [[interval(sum((v[i][j]*(1/w) for v,w in zip(blocks,W,strict=True)),I(0)))
             for j in range(3)] for i in range(3)]


@lru_cache(maxsize=32)
def product_set(r,lam,name):
    D=design(r,lam,name)
    B=inverse(D["K"])
    T=[[fd(row,a) for row in B] for a in D["Z"]]
    P=schur(D["base"],D["Z"],T)
    return B,T,build_S(D,[D["base"]]*7),build_S(D,[P]*7)


def least(doc,lam,raw=False):
    r,d,b=validate(doc,lam)
    D=design(r,lam,doc["case"])
    B,T,S0,S=product_set(r,lam,doc["case"])
    forcing=imat(D["D"],d)
    free=sqrt(dot(forcing,solve3(S0,forcing)))
    hidden=sqrt(dot(forcing,solve3(S,forcing)))
    radial=F(0);g=forcing.copy()
    gains=[]
    for m,w,C,y in zip(CHANNELS,W,D["C"],zip(*b),strict=True):
        rpow=[t**abs(m) for t in D["k"]]
        z=[f(t)/u for t,u in zip(y,rpow,strict=True)]
        u=[fd(row,z) for row in B]
        radial+=f(w)*fd(u,z)
        low=[interval(fd(row,z)) for row in T[:len(C[0])]]
        g=[interval(a+v) for a,v in zip(g,imat(C,low),strict=True)]
        gains.append((rpow,u))
    require(radial>=0,"data norm")
    alpha=solve3(S,g)
    drive=dot(alpha,g)
    obs=sqrt(interval(radial)+drive)
    # Derivative of half the squared joint minimum, with raw (angular) data.
    prices=[ZERO]*len(r)
    for w,C,(power,u) in zip(W,D["C"],gains,strict=True):
        a=imat(list(zip(*C)),alpha)
        for i in range(len(r)):
            grad=interval((interval(u[i])*w+dot(a,[interval(row[i]) for row in T[:len(a)]]))*rat(1/power[i]))
            prices[i]+=size(grad)**2/w
    weights=[up_sqrt(z,DIG) for z in prices]
    norm=up_sqrt(sum(size(a)**2 for a in alpha),DIG)
    if raw:return free,hidden,obs,norm,weights
    out=dict(axis_only=bounds(free),invisible=bounds(hidden),fit=bounds(obs),
          samples_only=bounds(sqrt(interval(radial))),extra_axis=bounds(sqrt(drive)),
          alpha_norm_hi=outward(norm,True,18),data_sensitivities_hi=[outward(v,True,18) for v in weights],
          fit_over_invisible=bounds(div(obs,hidden)) if hidden.a>0 else None)
    if "bounds" in doc:
        e=doc["bounds"]
        require(set(e)=={"M","chi","surface"},"three data bounds")
        M,chi=parse(e["M"]),parse(e["chi"])
        err=list(map(parse,e["surface"]))
        require(len(err)==len(r) and min(M,chi,*err)>=0,"bound units")
        loss=norm*chi+sum(x*y for x,y in zip(err,weights,strict=True))
        # Dual norm inequality for the lower witness. Never divide by zero.
        val=max(ZERO,obs.a-loss/obs.a) if obs.a>0 else ZERO
        out.update(norm_with_error_lo=outward(val,False,24),
          status="inconsistent" if val>M else "feasible_relaxation" if obs.b<=M else "unresolved")
    return out


def trial(r,d,name,lam,tau):
    """Enclose the exact minimizer of N^2 + E^2/tau subject to the three rows."""
    require(tau>0,"positive regularizer")
    D=design(r,lam,name)
    t=f(tau)
    n=len(r)
    groups=[]
    for m in range(4):
        w=[v*u**(2*m) for v,u in zip(D["weights"],D["k"])]
        K=[[z+(t/w[i] if i==j else 0) for i,z in enumerate(row)] for j,row in enumerate(D["K"])]
        B=inverse(K)
        T=[[fd(row,a) for row in B] for a in D["Z"]]
        groups.append((w,T,schur(D["base"],D["Z"],T)))
    S=build_S(D,[groups[abs(k)][2] for k in CHANNELS])
    drive=imat(D["D"],d)
    dual=solve3(S,drive)
    h=interval(dot(dual,drive))
    cost=I(0)
    for k,C,w in zip(CHANNELS,D["C"],W,strict=True):
        wt,T,_=groups[abs(k)]
        b=imat(list(zip(*C)),dual)
        for i in range(n):
            v=dot(b,[interval(u[i]) for u in T[:len(b)]])
            cost=cost+interval(sq(v)*rat(t*t/wt[i]/f(w)))
    norm=interval(h-cost*(1/tau))
    require(h.b>=0 and norm.b>=0 and cost.b>=0,"negative quadratic")
    return h,norm,cost,dual


def search_tau(r,d,name,lam,M2):
    """Proposal only. High-precision grids neither certify nor exclude anything."""
    D=design(r,lam,name)
    with mp.workdps(65):
        def m(v):
            if isinstance(v,I):return m((v.a+v.b)/2)
            return mp.mpf(str(v.numerator))/mp.mpf(str(v.denominator))
        def mat(v):return mp.matrix([[m(x) for x in a] for a in v])
        K=mat(D["K"]);Z=mat(D["Z"]);H=mat(D["base"])
        C=[mat(z) for z in D["C"]]
        w=[m(v) for v in W]
        c=mat(D["D"])*mp.matrix([m(z) for z in d])
        wt=[mp.diag([1/m(u*v**(2*k)) for u,v in zip(D["weights"],D["k"])]) for k in range(4)]
        def test(logtau):
            tau=mp.exp(logtau)
            B=mp.matrix(3);G=mp.matrix(3)
            for k in range(4):
                T=mp.inverse(K+wt[k]*tau)*Z.T
                A0=H-Z*T
                A1=T.T*wt[k]*T
                for j,i in enumerate(CHANNELS):
                    if abs(i)!=k:continue
                    L=C[j];l=L.cols
                    B+=L*A0[:l,:l]*L.T/w[j]
                    G+=L*A1[:l,:l]*L.T/w[j]
            p=mp.lu_solve(B,c)
            return (mp.fdot(c,p)-tau*mp.fdot(p,G*p))/m(M2)-1
        lo=mp.mpf(-150);hi=mp.mpf(45)
        if not (test(lo)>0 and test(hi)<0):
            raise ArithmeticError("no interior witness in proposal range")
        # Use bisection, then keep a feasible (slightly larger) tau.
        for _ in range(51):
            a=(lo+hi)/2
            if test(a)<0:hi=a
            else:lo=a
        return Q(str(mp.nstr(mp.exp(hi+mp.mpf("1e-12")),28)))


def constrained(doc,lam,M,chi=ZERO,tau=None):
    """M is an independent upper bound (possibly a synthetic one for a demo)."""
    require(M>=0 and chi>=0,"nonnegative budgets")
    r,d,_=validate(doc,lam)
    name=doc["case"]
    base,hide=least(doc,lam,True)[:2]
    if M>=hide.b:return dict(status="zero",RMS=["0","0"])
    if chi==0 and M<base.a:return dict(status="axis_infeasible")
    if M<=base.b:
        # A support at the unconstrained minimum tests the axis alone.
        b=imat(design(r,lam,name)["D"],d)
        a=solve3(product_set(r,lam,name)[2],b)
        loss=chi*up_sqrt(sum(size(x)**2 for x in a),DIG)
        if base.a**2-loss>M*base.b:return dict(status="axis_infeasible")
        return dict(status="unresolved_boundary")
    if tau is None:
        try:tau=search_tau(r,d,name,lam,M*M)
        except (ArithmeticError,ValueError,ZeroDivisionError):return dict(status="unresolved_proposal")
    h,norm,cost,a=trial(r,d,name,lam,tau)
    ell=up_sqrt(sum(size(z)**2 for z in a),DIG)
    low=sqrtlo(tau*max(ZERO,h.a-M*M-2*ell*chi))
    record=dict(tau=str(tau),objective=bounds(h),analytic=bounds(sqrt(norm)),
                alpha_norm_hi=outward(ell,True,18),RMS_lo=outward(low,False,25))
    if norm.b>M*M:return dict(status="lower_only",**record)
    hi=sqrt(cost).b
    require(low<=hi,"crossed prices")
    gap=outward((hi-low)/low,True,15) if low else None
    return dict(status="enclosed",RMS=bounds(I(low,hi),25),relative_width_hi=gap,**record)


def archive(save=False):
    if save:require(not TARGET.exists(),"prior BF")
    prior=read(TARGET) if not save else None
    records={};files={}
    for k in ["target",*ARMS]:
        value=name_input(k)
        path=DEST/(k+".json")
        if save:write(path,value)
        else:require(read(path)==value,"observation changed "+k)
        files[k]=sha(path)
        for lam in [Q(5,2),Q(4),Q(8)]:
            v=least(value,lam)
            records[k+"_"+str(lam)]=v
            print(k,lam,"base / invisible / fit / ratio",*[v[t][0] for t in
                     ("axis_only","invisible","fit","fit_over_invisible")],flush=True)
    doc=name_input("target")
    free,hide=least(doc,Q(4),True)[:2]
    mid=Q(outward(sqrtlo(free.a*hide.a),False,20))
    tau=None if save else Q(prior["demo"]["tau"])
    result=constrained(doc,Q(4),mid,tau=tau)
    require(result["status"]=="enclosed" and Q(result["relative_width_hi"])<Q("1e-7"),"wide demo")
    print("demo M",mid,"dimensionless RMS",result["RMS"],"gap",result["relative_width_hi"])
    values=dict(registration=LOCK_NOTE,inputs=files,source=sha(SOURCE),prices=records,
                demo=dict(synthetic=True,M=str(mid),ellipse=4,**result))
    if save:write(TARGET,values)
    else:require(prior==values,"price changed")
    return values


if __name__=="__main__":
    if not __debug__:raise RuntimeError("no -O")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--save",action="store_true")
    p.add_argument("--file",type=Path)
    p.add_argument("--ellipse",type=Q)
    p.add_argument("--M",type=Q)
    p.add_argument("--chi",type=Q)
    p.add_argument("--tau",type=Q)
    a=p.parse_args()
    if a.file:
        if a.save or a.ellipse is None:p.error("use --file and --ellipse")
        src=exact(a.file)
        values=dict(thresholds=least(src,a.ellipse))
        if a.M is not None:
            values["price"]=constrained(src,a.ellipse,a.M,a.chi or ZERO,a.tau)
        elif a.chi is not None or a.tau is not None:p.error("need --M for a price")
        print(json.dumps(values,indent=2))
    else:
        if any(x is not None for x in [a.ellipse,a.M,a.chi,a.tau]):p.error("specify --file")
        archive(a.save)
