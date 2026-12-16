"""BD. Forward, inverse and uniform estimates under specified geometric control.

The defaults of the archive are mathematical examples only. See the paper, Section 3 and Appendix A.
No physical geometry norm, axis error or background error is estimated.
"""
import argparse
import json
from paths import HERE,OUT,read,write,sha
from rigorous import Q,ONE,ZERO,up_sqrt,require,outward
from tube import constants,rows,positive_root,lower_sqrt,power_bound
from endpoints import ETA,V,estimate,TARGET

LOCK_NOTE="a9afcf0ad844eaded3b5db2a9e4736699eb5df7dd0255818565f3eab92470347"  # historical metadata only, FORECAST_2026-12-16_BD
FILE=OUT/"geometry_bound.json"


def small(name,labels):
    data=read(TARGET)["cases"][name]
    return list(map(Q,data["label_hi" if labels else "geometric_hi"]))


def parameters(name,R,p,B):
    require(0<R<=1 and type(p) is int and p>=4 and B>=1,"invalid tube or background")
    return constants(rows(name),p,R)


def forward(name,axis,R,p,B,local,tube,labels=False):
    parameters(name,R,p,B)
    require(0<=tube<=ETA,"whole-tube norm")
    return estimate(name,axis,local,R,p,V*tube*B/R**p,labels=labels)


def inverse(name,E,R,p,B,local,tube,labels=False):
    b2,b3,W,sigma=parameters(name,R,p,B)
    require(0<=local<=ETA and 0<=tube<=ETA and E>=0,"uncertainty")
    c3,c2=small(name,labels)
    M=V*tube*B/R**p
    def upper(k,b,c):
        if E==0:
            # The limiting condition as the test tube shrinks.
            t=ZERO;v=c*local**2
        else:
            t=R if not M else min(R,positive_root((k+1)*R*E*lower_sqrt(Q(p+1))/((p-k)*M),p+1))
            if t==0:t=R
            v=c*local**2+b*(E*R/t**(k+1)+M*t**(p-k)/lower_sqrt(Q(p+1)))
        if k==3:v/=sigma
        return dict(test_radius=str(t),upper=outward(v,True,24))
    return dict(axis=upper(3,b3,c3),quadratic=upper(2,b2,min(W*c3,c2)))


def slope(name,R,p,B,K,labels=False):
    """Local eta and tube eta <= K times actual axis amplitude."""
    require(K>0,"positive cone parameter")
    b2,b3,W,sigma=parameters(name,R,p,B)
    c3,_=small(name,labels)
    a=min(ETA/K,sigma/(2*c3*K*K))
    m=V*K*B/R**p
    value,t=power_bound(sigma/(2*b3),3,R,p,m)
    require(0<=value<=V*K*B and 0<a<=ETA/K,"bound")
    return dict(axis_range_hi_inclusive=outward(a,False,26),slope_lo=outward(value,False,26),
             test_radius=str(t),slope_hi=outward(V*K*B,True,8))


def archive(save=False):
    if save:require(not FILE.exists(),"prior BD")
    cases={}
    # Artificial conditions. No inference of a derivative bound from the numerical databases.
    R,p,B,K=Q(1,10),6,Q(2),Q(100)
    for name in read(TARGET)["cases"]:
        a=slope(name,R,p,B,K)
        D=Q(a["axis_range_hi_inclusive"])
        u=Q(a["slope_lo"])
        require(u>0 and D>0,"working precision")
        vals=[]
        for direction in ((Q(3,5),-Q(4,5)),(Q(4,5),Q(3,5))):
            d=[D*x for x in direction]
            y=forward(name,d,R,p,B,D*K,D*K)
            require(Q(y["RMS_lo"])+Q(1,10**24)>=D*u,"cone underestimates")
            vals.append(dict(d=list(map(str,d)),RMS_lo=y["RMS_lo"]))
        cases[name]=dict(cone=a,points=vals)
        print(name,"A through",a["axis_range_hi_inclusive"],"lower slope",a["slope_lo"],flush=True)
    ans=dict(registration=LOCK_NOTE,endpoint=sha(TARGET),synthetic=True,R=str(R),p=p,
             B=str(B),K=str(K),cases=cases)
    if save:write(FILE,ans)
    else:require(read(FILE)==ans,"different examples")
    return ans


if __name__=="__main__":
    if not __debug__:raise RuntimeError("no -O")
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("--save",action="store_true")
    a.add_argument("--case")
    for v in ("R","background","local","tube","observed-upper","K"):
        a.add_argument("--"+v,type=Q)
    a.add_argument("--p",type=int)
    a.add_argument("--axis",type=Q,nargs=2)
    a.add_argument("--labels",action="store_true")
    a._negative_number_matcher=__import__("re").compile(r"^-(?:[0-9]+/[0-9]+|[0-9]*\.?[0-9]+(?:[eE][-+]?[0-9]+)?)$")
    v=a.parse_args()
    if v.case is None:
        if v.labels or any(u is not None for k,u in vars(v).items() if k not in ("save","labels")):
            a.error("choose --case")
        archive(v.save)
    else:
        if v.save or None in [v.R,v.p,v.background] or sum(u is not None for u in (v.axis,v.observed_upper,v.K))!=1:
            a.error("give --R --p --background and one of --K, --axis, --observed-upper")
        args=(v.R,v.p,v.background)
        if v.K is not None:
            if v.local is not None or v.tube is not None:a.error("cone uses --K alone")
            result=slope(v.case,*args,v.K,v.labels)
        else:
            if None in [v.local,v.tube]:a.error("give --local and --tube")
            fn=forward if v.axis is not None else inverse
            result=fn(v.case,v.axis if v.axis is not None else v.observed_upper,*args,v.local,v.tube,v.labels)
        print(json.dumps(result,indent=2))
