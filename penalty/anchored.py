"""BJ. A price conditional on one or more extra signed observations.

The cost is the same seven-channel, 12-radius RMS throughout. Additional
radii supply constraints with zero objective weight. The ellipse is never
redefined when an extra observation is used.
"""
from functools import lru_cache
import argparse
import json
from pathlib import Path
import mpmath as mp
from analytic_price import (F,Q,ONE,ZERO,I,IDX,CHANNELS,W,
    BASE,DEST,read,write,exact,sha,HERE,OUT,SOURCE,DIG,SCALE,FMT,RHO,
    kernel,Pair,design,validate,parse,f,rat,interval,dot,sqrt,div,up_sqrt,
    sqrtlo,sq,fd,inverse,schur,build_S,solve3,imat,size,require,bounds,outward,name_input)

LOCK_NOTE="7725f9fa93ae04d53e59862698fad8b6212a8686182d660e0b79388825e2707e"  # historical metadata only, FORECAST_2026-12-17_BJ
FILE=DEST/"anchors.json"
SETS={"04":(4,),"06":(6,),"both":(4,6)}


def anchored(code):
    doc=name_input("P")
    src=exact(OUT/"blind801/shaped/summary.json")
    z=exact(BASE)
    rho=[Q(x,100) for x in SETS[code]]
    doc["extra_r"]=list(map(str,[v*SCALE for v in rho]))
    doc["extra_signed"]=[[str(src["B1_T"][src["rhos"].index(v)][src["ms"].index(k)]/z["B_ax"])
                        for k in CHANNELS] for v in rho]
    return doc


def prepare(doc,lam):
    r,d,z=validate(doc,lam)
    extra=tuple(map(parse,doc["extra_r"]))
    y=[list(map(parse,t)) for t in doc["extra_signed"]]
    require(0<len(y)==len(extra) and list(extra)==sorted(set(extra)) and 0<extra[0]<=extra[-1]<r[0]
            and all(len(t)==len(W) for t in y),"nonpositive, duplicate, misplaced or missing observation")
    return r,extra,d,y+z


@lru_cache(maxsize=20)
def expanded(r,extra,lam,name):
    D=design(r,lam,name).copy()
    k=[f(v/r[-1]) for v in extra]+D["k"]
    x0,B,q=D["x0"],D["B"],D["q"]
    x=[x0+B*v*v for v in k]
    K=[[kernel(a,b,q) for b in x] for a in x]
    T=[kernel(Pair(x0,B),u,q) for u in x]
    Z=[[t.b for t in T],[t.x for t in T]]
    D.update(k=k,n=len(k),na=len(extra),x=x,K=K,Z=Z)
    # The original flux weights apply only to the measured core.
    D["U"]=[[F(0)]*len(extra)+[w*v**(2*m) for w,v in zip(D["weights"],k[len(extra):],strict=True)]
             for m in range(4)]
    return D


@lru_cache(maxsize=20)
def direct(r,extra,lam,name):
    D=expanded(r,extra,lam,name)
    T=oneblock(D,F(0),0)
    return [T]*7,build_S(D,[T[2]]*7)


def oneblock(D,t,m):
    V=D["U"][m]
    K=[[x+(t/w if w and i==j else F(0)) for j,x in enumerate(row)] for i,(w,row) in enumerate(zip(V,D["K"],strict=True))]
    B=inverse(K)
    T=[[fd(row,z) for row in B] for z in D["Z"]]
    return B,T,schur(D["base"],D["Z"],T)


def dual(D,S,blocks,d,z,tau=ZERO):
    q=imat(D["D"],d);radial=F(0);memo=[]
    for m,C,w,y,(B,T,_) in zip(CHANNELS,D["C"],W,zip(*z),blocks,strict=True):
        rad=[u**abs(m) for u in D["k"]]
        target=[f(t)/u for t,u in zip(y,rad,strict=True)]
        v=[fd(row,target) for row in B]
        radial+=f(w)*fd(v,target)
        x=imat(C,[interval(fd(row,target)) for row in T[:len(C[0])]])
        q=[interval(a+b) for a,b in zip(q,x,strict=True)]
        memo.append((rad,T,v))
    alpha=solve3(S,q)
    drive=dot(q,alpha)
    value=interval(radial)+drive
    a=up_sqrt(sum(size(q)**2 for q in alpha),DIG)
    loss=[I(0) for _ in range(len(z))]
    for C,w,(rad,T,v) in zip(D["C"],W,memo,strict=True):
        h=imat(list(zip(*C)),alpha)
        for i,t in enumerate(rad):
            g=interval((interval(v[i])*w+dot(h,[interval(row[i]) for row in T[:len(h)]]))*rat(1/t))
            loss[i]=loss[i]+sq(g)*(1/w)
    charge=[sqrt(v).b for v in loss]
    E=interval(dot(loss[D["na"]:],[rat(1/v) for v in D["weights"]]))
    return dict(value=value,norm=sqrt(value),alpha=a,anchor=charge[:D["na"]],core=sqrt(E).b,
                cost2=interval(E*tau**2),analytic2=interval(value-E*tau),radial=sqrt(interval(radial)),drive=sqrt(drive))


def fit_pair(doc,lam):
    r,extra,d,z=prepare(doc,lam)
    D=expanded(r,extra,lam,doc["case"])
    blocks,S=direct(r,extra,lam,doc["case"])
    vanish=z[:len(extra)]+[[ZERO]*7 for _ in r]
    return dual(D,S,blocks,d,z),dual(D,S,blocks,d,vanish)


def probe(doc,lam,tau):
    require(tau>0,"positive price parameter")
    r,extra,d,z=prepare(doc,lam)
    D=expanded(r,extra,lam,doc["case"])
    blocks0=[oneblock(D,f(tau),m) for m in range(4)]
    blocks=[blocks0[abs(m)] for m in CHANNELS]
    S=build_S(D,[q[2] for q in blocks])
    return dual(D,S,blocks,d,z[:len(extra)]+[[ZERO]*7 for _ in r],tau)


def locate(doc,lam,M):
    """Solve for a trial weight in multiprecision, outside the eventual enclosure."""
    r,extra,d,z=prepare(doc,lam)
    D=expanded(r,extra,lam,doc["case"])
    with mp.workdps(75):
        def g(v):
            if isinstance(v,I):return g((v.a+v.b)/2)
            return mp.mpf(str(v.numerator))/mp.mpf(str(v.denominator))
        cv=lambda a:mp.matrix([[g(u) for u in row] for row in a])
        b=cv(D["D"])*mp.matrix(list(map(g,d)))
        Z=cv(D["Z"]);K=cv(D["K"]);H=cv(D["base"])
        F0=mp.matrix([[g(x[i])/g(u)**abs(m) for i,m in enumerate(CHANNELS)]
                      for u,x in zip(D["k"],z[:len(extra)]+[[ZERO]*7 for _ in r],strict=True)])
        V=[mp.diag([1/g(w) if w else 0 for w in row]) for row in D["U"]]
        P=[cv(c) for c in D["C"]]
        W0=list(map(g,W));M2=g(M)**2
        def run(a):
            tau=mp.exp(a);B=mp.matrix(3)
            value=0;h=b.copy();memo=[]
            for k in range(4):
                U=mp.inverse(K+tau*V[k]);T=Z*U
                J=H-T*Z.T
                for j,i in enumerate(CHANNELS):
                    if abs(i)!=k:continue
                    L=P[j];m=L.cols;w=W0[j]
                    B+=L*J[:m,:m]*L.T/w
                    v=U*F0[:,j]
                    h+=L*(Z*v)[:m,:]
                    value+=w*mp.fdot(v,F0[:,j])
                    memo.append((V[k],T[:m,:].T*L.T,w,v))
            p=mp.lu_solve(B,h)
            value+=mp.fdot(h,p)
            for U,A,w,v in memo:
                u=w*v+A*p
                value-=tau*mp.fdot(u,U*u)/w
            return value/M2-1
        low=mp.mpf(-155);high=mp.mpf(40)
        require(run(low)>0 and run(high)<0,"no interior price in trial range")
        for _ in range(49):
            mid=(low+high)/2
            if run(mid)>0:low=mid
            else:high=mid
        return Q(mp.nstr(mp.exp(high+mp.mpf("1e-11")),28))


def claim(doc,lam,M,chi=ZERO,err=None,tau=None):
    r,e,d,z=prepare(doc,lam)
    err=[ZERO]*len(e) if err is None else err
    require(len(err)==len(e) and min(M,chi,*err)>=0,"provide nonnegative row and surface budgets")
    fit,hide=fit_pair(doc,lam)
    if M>=hide["norm"].b:return dict(status="zero",RMS=["0","0"])
    def spend(c):return chi*c["alpha"]+sum(t*v for t,v in zip(err,c["anchor"],strict=True))
    # Test anchor and axis feasibility by using only the extra samples.
    D=expanded(r,e,lam,doc["case"]).copy()
    n=len(e)
    D.update(n=n,k=D["k"][:n],K=[row[:n] for row in D["K"][:n]],
             Z=[row[:n] for row in D["Z"]],U=[[F(0)]*n for _ in range(4)],weights=[])
    T=oneblock(D,F(0),0)
    base=dual(D,build_S(D,[T[2]]*7),[T]*7,d,z[:n])
    if base["value"].a-spend(base)>base["norm"].b*M:
        return dict(status="infeasible")
    loss=hide["value"].a-spend(hide)-hide["norm"].b*M
    lo=max(ZERO,loss/hide["core"]) if hide["core"] else ZERO
    baseline=outward(lo,False,26)
    if tau is None:
        if M<=base["norm"].b:return dict(status="unresolved_boundary",RMS_lo=baseline)
        try:tau=locate(doc,lam,M)
        except (ArithmeticError,ValueError,ZeroDivisionError):return dict(status="lower_only",RMS_lo=baseline)
    v=probe(doc,lam,tau)
    lo=max(lo,sqrtlo(tau*max(ZERO,v["value"].a-2*spend(v)-M*M)))
    other=dict(tau=str(tau),support_lo=baseline,analytic=bounds(sqrt(v["analytic2"])),
               objective=bounds(v["value"]),RMS_lo=outward(lo,False,26))
    if v["analytic2"].b>M*M:return dict(status="lower_only",**other)
    hi=sqrt(v["cost2"]).b
    require(hi>=lo,"crossed bounds")
    return dict(status="enclosed",RMS=bounds(I(lo,hi),26),
           mT=bounds(I(lo,hi)*(1000*Q(doc["B_axis_T"])),17) if "B_axis_T" in doc else None,
           gap_hi=outward((hi-lo)/lo,True,15) if lo else None,**other)


def archive(save=False):
    if save:require(not FILE.exists(),"prior BJ")
    prior=None if save else read(FILE)
    files={};vals={}
    for key in SETS:
        doc=anchored(key);path=DEST/("in"+key+".json")
        if save:write(path,doc)
        else:require(read(path)==doc,"changed anchor")
        files[key]=sha(path)
        for l in (Q(5,2),Q(4),Q(8)):
            a,b=fit_pair(doc,l);A=a["norm"];B=b["norm"]
            k=key+"_"+str(l)
            rec=dict(fit=bounds(A),invisible=bounds(B),ratio=bounds(div(B,A)))
            print(k,"fit/hide/ratio",*[float(x) for x in (A.a,B.a,B.a/A.b)],flush=True)
            if B.a>A.b:
                M=Q(outward(sqrtlo(A.a*B.a),False,24))
                old=prior and prior["records"][k]["demo"].get("tau")
                v=claim(doc,l,M,tau=Q(old) if old else None)
                rec["demo"]=dict(M=str(M),synthetic=True,**v)
                print("price",v["status"],v.get("mT"),v.get("gap_hi"),flush=True)
            vals[k]=rec
    obj=dict(registration=LOCK_NOTE,inputs=files,records=vals)
    if save:write(FILE,obj)
    else:require(obj==prior,"changed prices")


if __name__=="__main__":
    if not __debug__:raise RuntimeError("no -O")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--save",action="store_true")
    p.add_argument("--file",type=Path)
    p.add_argument("--ellipse",type=Q)
    p.add_argument("--M",type=Q)
    p.add_argument("--chi",type=Q)
    p.add_argument("--errors",nargs="+",type=Q)
    p.add_argument("--tau",type=Q)
    a=p.parse_args()
    if a.file:
        if a.save or None in [a.ellipse,a.M,a.chi,a.errors]:p.error("give ellipse, M, chi, errors")
        print(json.dumps(claim(exact(a.file),a.ellipse,a.M,a.chi,a.errors,a.tau),indent=2))
    else:
        if any(x is not None for x in (a.ellipse,a.M,a.chi,a.errors,a.tau)):p.error("specify --file")
        archive(a.save)
