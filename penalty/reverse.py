"""Test a change of sign at fixed amplitude. Exact dual lower bounds ignore the core."""
from paths import OUT,read,sha
from rigorous import Q,require,exact,outward,up_sqrt,dot
from compass import LOCK,INDEX,package,validate,S,parse,bracket,fan,opposite

FOLDER=OUT/"handedness"
REPORT=OUT/"handedness.json"


def single(p,i):
    # Same raw matrices, one vertex only. Reuse a component bound valid
    # for all controls at this vertex, including reoptimized y.
    from math import ceil
    from compass import B
    M=ceil(2*B*max(up_sqrt(dot(r,r)) for r in p["models"][i]["axis"]))
    return dict(H={(0,0,0):p["H"][i,i,i]},pairs={(0,0):p["pairs"][i,i]},
                modes=p["modes"],max_component=M,names=[p["names"][i]])


def verify(p,d,proof):
    require(proof["d"]==d,"changed direction or size")
    out={}
    validate(p,proof,details=out)
    require(out["core"]==0 and out["shell"]>0,"core must be absent")
    lower=S+(dot(out["g"][:2],d)-out["budget"])/out["shell"]
    upper=out["inner_shell"]
    require(0<=lower<=upper,"reversed bounds")
    return dict(names=p["names"],outer_lo_mT=outward(10*lower,False,7),
                outer_hi_mT=outward(10*upper,True,7),excluded=lower>S,feasible=upper<=S,
                width_hi_mT=outward(10*(upper-lower),True,7))


def extremes(pts):
    shortest=longest=None
    for i,a in enumerate(pts):
        b=pts[i+1] if i+1<len(pts) else opposite(pts[0])
        x,y=a["u"][:2],b["u"][:2]
        v=[r-l for r,l in zip(y,x)]
        t=min(Q(1),max(Q(0),-dot(x,v)/dot(v,v)))
        q=[u+t*w for u,w in zip(x,v)]
        e=dot(q,q)
        if shortest is None or e<shortest:shortest=e
        if longest is None or dot(x,x)>longest:longest=dot(x,x)
    h=max(dot(a["l"],a["l"]) for a in pts)
    ratio=max(fan(pts))[0]
    # Every direction has a point feasible at the shortest inner chord
    # distance. No ball can exceed the smallest outer plane distance.
    return dict(all_angles_mm_lo=outward(10*shortest/up_sqrt(shortest),False,6),
                all_angles_mm_hi=outward(10*up_sqrt(1/h),True,6),
                best_mm_lo=outward(10*longest/up_sqrt(longest),False,6),
                best_mm_hi=outward(10*ratio*up_sqrt(longest),True,6))


def run(p=None):
    if p is None:p=package()
    a,b=exact(LOCK)["d"];d=[a,-b]
    records=[]
    for item in [p]+[single(p,i) for i in range(len(p["names"]))]:
        tag="all" if item is p else item["names"][0]
        path=FOLDER/f"{tag}.json"
        result=verify(item,d,exact(path))
        result["sha256"]=sha(path)
        print(tag,result["outer_lo_mT"],result["outer_hi_mT"],"excluded",result["excluded"],flush=True)
        records.append(result)
    pts=[parse(z) for z in read(INDEX)["inner"]]
    plus,minus=bracket(pts,d),bracket(pts,[a,b])
    n=up_sqrt(dot(d,d))
    obj=dict(compass_sha256=sha(INDEX),nominal_lo_mm=outward(10*dot(d,d)/n/minus["hi"],False,6),
             reverse_lo_mm=outward(10*dot(d,d)/n/plus["hi"],False,6),reverse_hi_mm=outward(10*n/plus["lo"],True,6),
             ratio_lo=outward(plus["lo"]/minus["hi"],False,6),directional=extremes(pts),
             min_outer=records,gate_individual=all(z["excluded"] for z in records[1:]),
             gate_joint=records[0]["excluded"],gate_width=Q(records[0]["width_hi_mT"])<=Q(".03"))
    require(obj==read(REPORT),"different signed result")
    print("Coarse fan only, common inradius (mm) >", obj["directional"]["all_angles_mm_lo"])
    return obj
