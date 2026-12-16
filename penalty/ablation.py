"""BM. Analytic interpolation, homogeneous physical rows, signed axis and reversed axis.

Use the same inner sample, original ellipse coordinates and core weights.
Purity of the comparison is essential: the same absolute analytic norm budget
is used across the four rows. Changing d is an algebraic comparison only.
"""
import argparse
from functools import lru_cache
from anchored import (FILE,anchored,fit_pair,claim,Q,F,ONE,ZERO,read,write,sha,
               DEST,HERE,interval,rat,sqrt,bounds,require,div,fd,inverse,f,W,CHANNELS,outward)
from anchor_cover import raw,START,END
from analytic_joint import inverse_vandermonde
from anchor_edge import FILE as EDGE
from anchor_cover import TARGET as COVER
from analytic_price import kernel
import json

LOCK_NOTE="f24d0007ccf13f24a7fadcffe73ea0e2c02a41fe61c44885bce5a78786666291"  # historical metadata only, FORECAST_2026-12-17_BM
OUTPUT=DEST/"ablation.json"


def remove(doc,lam):
    D,d,y=raw(doc,Q(4))
    K=[[kernel(u,v,1/f(lam)**2) for u in D["x"]] for v in D["x"]]
    U=inverse(K)
    a=sum(f(w)*fd(v,[fd(row,v) for row in U]) for v,w in zip(y,W,strict=True))
    b=sum(f(w)*z[0]**2*U[0][0] for z,w in zip(y,W,strict=True))
    return sqrt(interval(a)),sqrt(interval(b))


def tail(doc):
    D,d,y=raw(doc,END)
    T=inverse_vandermonde(D["x"])[0:-1]
    top=T[-1]
    n=len(T)
    for j in range(n-1):
        require(fd(top,[x**j for x in D["x"]])==0,"degree not removed")
    a=sum(f(w)*sum(fd(row,b)**2*f(END)**(2*j) for j,row in enumerate(T))
          for b,w in zip(y,W,strict=True))
    b=sum(f(w)*(top[0]*z[0])**2 for z,w in zip(y,W,strict=True))/fd(top,[fd(row,top) for row in D["K"]])
    return sqrt(interval(a)),sqrt(interval(b))


def cover(doc):
    rows=read(EDGE)["rows"]+read(COVER)["rows"][1:]
    out=[]
    left=START
    a0,h=remove(doc,START)
    limit=div(h,a0)
    inside=None
    for row in rows:
        require(Q(row["left"])==left,"bad endpoints")
        if row["right"]=="infinity":
            a,h=tail(doc)
            out.append(outward(h.a/a.b,False,13));break
        t=Q(row["right"])
        a,b=remove(doc,t)
        if inside is None:inside=div(b,a)
        out.append(outward(h.a/a.b,False,13))
        left,h=t,b
    require(len(out)==len(rows) and left==END,"domain ended")
    return dict(core_lower_ratios=out,infimum=[outward(min(map(Q,out)),False,13),outward(inside.b,True,13)],
                endpoint_limit=bounds(limit))


def pure_trial(doc,lam,tau):
    # Pure case with a single extra observation. Core is forced by interpolation only.
    from anchored import oneblock,dual
    D,d,y=raw(doc,lam)
    value=F(0);cost=F(0);t=f(tau)
    for m,w,a in zip(CHANNELS,W,y,strict=True):
        B,T,_=oneblock(D,t,abs(m))
        value+=f(w)*B[0][0]*a[0]**2
        cost+=f(w)*a[0]**2*t**2*sum(row[0]**2/p for row,p in zip(B[1:],D["U"][abs(m)][1:],strict=True))
    return interval(value),interval(cost),interval(value-cost/t)


def pure_price(doc,lam,M,tau=None):
    a,b=remove(doc,lam)
    if M>=b.b:return dict(status="zero",mT=["0","0"])
    require(a.a<M,"budget below sample price")
    if tau is None:
        # High-precision interpolation search only for the proposal.
        import mpmath as mp
        D,d,y=raw(doc,lam)
        with mp.workdps(70):
            num=lambda t:mp.mpf(str(t.numerator))/mp.mpf(str(t.denominator))
            K=mp.matrix([[num(v) for v in row] for row in D["K"]])
            P=[mp.diag([1/num(t) if t else 0 for t in row]) for row in D["U"]]
            vals=[sum(num(w)*num(z[0])**2 for z,w,m in zip(y,W,CHANNELS) if abs(m)==i) for i in range(4)]
            def norm(a):
                v=0
                for coeff,m in zip(vals,P):
                    z=mp.inverse(K+m*mp.exp(a))[:,0]
                    v+=coeff*mp.fdot(z,K*z)
                return v
            lo=mp.mpf(-155);hi=mp.mpf(20)
            require(norm(lo)>num(M)**2>norm(hi),"search")
            for j in range(49):
                t=(lo+hi)/2
                if norm(t)>num(M)**2:lo=t
                else:hi=t
            tau=Q(mp.nstr(mp.exp(hi+mp.mpf("1e-11")),30))
    v,c,n=pure_trial(doc,lam,tau)
    require(n.b<=M*M,"unaffordable pure")
    lo=sqrt((v-M*M)*tau).a;hi=sqrt(c).b
    require(0<lo<=hi,"interval")
    scale=Q(doc["B_axis_T"])*1000
    return dict(status="enclosed",tau=str(tau),mT=[outward(lo*scale,False,17),outward(hi*scale,True,17)])


def run(save=False):
    if save:require(not OUTPUT.exists(),"prior BM")
    ref=None if save else read(OUTPUT)
    doc=anchored("06")
    bj=read(FILE)["records"]
    result={}
    for lam in (Q(5,2),Q(4),Q(8)):
        key=str(lam)
        trial1=Q(bj["06_"+key]["demo"]["M"])
        free,hide=remove(doc,lam)
        trial2=Q(outward(hide.b,True,23))
        row=dict(anchor_demo=str(trial1),free_threshold=str(trial2))
        for label,s in [("no_rows",None),("zero",0),("P",1),("reverse",-1)]:
            src={**doc,"axis":[x*(s or 0) for x in map(Q,doc["axis"])]}
            if s is None:A,B=free,hide
            else:
                a,b=fit_pair(src,lam)
                A,B=a["norm"],b["norm"]
            entry=dict(observations=bounds(A),zero_core=bounds(B),ratio=bounds(div(B,A)))
            print(key,label,"fit / hide / ratio",float(A.a),float(B.a),float(B.a/A.b),flush=True)
            for test,v in [("anchor_demo",trial1),("free_threshold",trial2)]:
                old=ref and ref["fixed"][key][label][test].get("tau")
                tau=Q(old) if old else None
                if s is None:u=pure_price(src,lam,v,tau)
                else:u=claim(src,lam,v,tau=tau)
                require(u["status"] in ("enclosed","zero"),"interior")
                print(test,"mT",u["mT"],flush=True)
                entry[test]=u
            row[label]=entry
        row["controls"]=dict(fits=all(Q(row[j]["observations"][1])<=trial2 for j in ("zero","P","reverse")),
                     separated=Q(row["P"]["zero_core"][0])>trial2>=hide.b)
        result[key]=row
    tests=cover(doc)
    print("pure scale infimum",tests["infimum"],"edge limit",tests["endpoint_limit"])
    obj=dict(registration=LOCK_NOTE,input=sha(FILE),extension=sha(EDGE),fixed=result,pure=tests)
    if save:write(OUTPUT,obj)
    else:require(obj==ref,"changed ablation")


if __name__=="__main__":
    if not __debug__:raise RuntimeError("no -O")
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("--save",action="store_true")
    run(a.parse_args().save)
