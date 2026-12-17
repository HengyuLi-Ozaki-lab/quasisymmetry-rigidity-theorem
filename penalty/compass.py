"""A proof-carrying radial fan for all ITER01 n=3 axis directions.

Exact verification uses only integers and rational operations. Shape recovery
is affine in the two axis components and the shared y after a response is fixed.
"""
from itertools import combinations_with_replacement as multisets
from math import ceil
from paths import OUT, read, sha
from rigorous import (Q,ZERO,exact,require,dot,up_sqrt,outward,continuous,labels,
                      atom,CORE100,OUTER100)
from envelope import load_models, pieces
from radius import build,block,integral

T,S,B=Q(6,100),Q(95,100),Q(29,10)
LOCK=OUT/"fixed7.proof.json"
ARCH=OUT/"compass"
INDEX=OUT/"compass.json"


def cross(u,v):
    return u[0]*v[1]-u[1]*v[0]


def coordinate_matrices(data,cert):
    """Pair lifts X_ij=[t(d_R), t(d_Z), Dt] in the two translation rows and a free identity."""
    ctx=[]
    for d in ([1,0],[0,1]):
        obj=dict(cert,d=d,x=[0]*26)
        ctx.append(build(obj,data))
    L,R=ctx
    require(L["free"]==R["free"] and L["div"]==R["div"],"basis mismatch")
    pairs={}
    for key,(D,e,U) in L["terms"].items():
        H,g,V=R["terms"][key]
        require(D==H>0 and [r[1:] for r in U]==[r[1:] for r in V],"polarization mismatch")
        P=[[0]*26 for _ in range(26)]
        for s,t in enumerate(L["tr"]):P[t]=[e[s],g[s],*U[s][1:]]
        for j,k in enumerate(L["free"]):P[k][j+2]=D
        pairs[key]=(P,D)
    return L,R,pairs


def integer_gram(matrix,den,weights):
    """Integer numerator of M^T W M and one scalar denominator."""
    dw,w=weights
    H=[[0]*26 for _ in range(26)]
    for row,v in zip(matrix,w,strict=True):
        for j,a in enumerate(row):
            p=v*a
            out=H[j]
            for k in range(j,26):out[k]+=p*row[k]
    for i in range(26):
        for j in range(i):H[i][j]=H[j][i]
    return H,dw*den**2


def package():
    cert=exact(LOCK)
    data=load_models(cert)
    pieces(data,cert,False) # check radii, indices, shared modes, positive mixed determinant
    L,R,pairs=coordinate_matrices(data,cert)
    core,shell=integral(CORE100),integral(OUTER100)
    p=len(core[1])
    H={}
    for ix in multisets(range(len(data)),3):
        divisor,left,mat=block(L,ix)
        den,right,_=block(R,ix)
        require(divisor==den,"inconsistent denominator")
        rows=[[a,b,*c[1:]] for a,b,c in zip(left,right,mat,strict=True)]
        H[ix]=(integer_gram(rows[:p],den,core),integer_gram(rows[p:],den,shell))
    # For every feasible d, bound both components by 2B times a row-norm bound.
    M=ceil(2*B*max(up_sqrt(dot(r,r)) for r in data[0]["axis"]))
    return dict(models=data,names=[t["source"] for t in cert["terms"]],
                modes=labels(cert["modes"]),pairs=pairs,H=H,max_component=M)


def rat_list(x):
    return [Q(v) for v in x]


def integer(x):
    from math import lcm
    f=lcm(*(v.denominator for v in x))
    return [int(v*f) for v in x],f


def mv(P,x):
    return [sum(a*b for a,b in zip(row,x,strict=True)) for row in P]


def core_support(proof):return sum((item["alpha"] for item in proof["dual"]),ZERO)


def shell_support(proof):return sum((item["eta"] for item in proof["dual"]),ZERO)


def validate(p,proof,details=None):
    """Check one inner point, recover its valid supporting half-plane in every direction."""
    u=rat_list(proof["d"]+proof["y"])
    require(len(proof["d"])==2 and len(u)==26 and dot(u[:2],u[:2])>0,"axis data")
    num,den=integer(u)
    field=[ZERO,ZERO]
    g=[ZERO]*26
    budget=ZERO
    for ix,tests in p["H"].items():
        for j,(M,h) in enumerate(tests):
            v=mv(M,num)
            sq=Q(sum(a*b for a,b in zip(v,num,strict=True)),h*den**2)
            field[j]=max(field[j],sq)
            if ix[0]==ix[2]:
                i=ix[0]
                part=proof["dual"][i]
                alpha=part[("alpha","eta")[j]]
                require(alpha>=0,"negative multiplier")
                if alpha:
                    L=up_sqrt(sq)
                    require(L>0,"vanishing support")
                    coef=alpha/(h*den*L)
                    g=[a+coef*b for a,b in zip(g,v,strict=True)]
                    budget+=alpha*(T,S)[j]
    require(len(proof["dual"])==len(p["names"]),"missing vertex")
    for (i,j),(P,D) in p["pairs"].items():
        x=[Q(z,D*den) for z in mv(P,num)]
        continuous(x,p["modes"],B)
        if i!=j:continue
        for mass,par in proof["dual"][i]["atoms"]:
            require(mass>=0,"negative peak weight")
            a=atom(p["modes"],par)
            for k,col in enumerate(zip(*P,strict=True)):g[k]+=mass*dot(a,col)/D
            budget+=mass*B
    budget+=2*B*up_sqrt(dot(g[2:],g[2:]))
    require(budget>0,"empty support")
    if details is not None:
        details.update(g=g,budget=budget,core=core_support(proof),shell=shell_support(proof),
                       inner_core=up_sqrt(field[0]),inner_shell=up_sqrt(field[1]))
    if details is not None and details.get("base_only"):return None
    # Shorten the exact plane to compact rationals. First round down, then
    # divide by an explicit bound on coordinatewise dot-product error.
    n=10**14
    plane=[Q((v*n)//budget,n+2*p["max_component"]) for v in g[:2]]
    core,shell=map(up_sqrt,field)
    require(core>0 and shell>0,"missing field")
    f=min(Q(1),T/core,S/shell)
    f=Q((f*10**14)//1,10**14)
    inner=[f*t for t in u]
    pairing=dot(plane,inner[:2])
    require(0<pairing<=1,"support contradicts feasibility")
    return dict(u=inner,l=plane,factor=f,core_hi=f*core,outer_hi=f*shell,score=pairing)


def opposite(pt):
    return {**pt,"u":[-v for v in pt["u"]],"l":[-v for v in pt["l"]]}


def between(a,b,t):
    return [x*(1-t)+y*t for x,y in zip(a,b,strict=True)]


def arc(a,b):
    """Exact minimum of max of the two endpoint supports on the chord."""
    x,y=a["u"][:2],b["u"][:2]
    require(cross(x,y)>0,"wrong ray order")
    c,d=a["l"],b["l"]
    u=dot(c,x)-dot(d,x)
    v=dot(c,y)-dot(d,y)
    guesses=[Q(0),Q(1)]
    if u*v<0:guesses.append(u/(u-v))
    vals=[(max(dot(c,z),dot(d,z)),t) for t in guesses for z in [between(x,y,t)]]
    val,t=min(vals)
    require(0<val<=1,"inconclusive chord")
    return 1/val,t


def fan(pts):
    require(len(pts)>=2 and pts[0]["u"][0]>0 and pts[0]["u"][1]==0 and
            all(p["u"][1]>0 for p in pts[1:]),"orient positive half-plane")
    loop=[*pts,opposite(pts[0])]
    return [(*arc(a,b),i) for i,(a,b) in enumerate(zip(loop[:-1],loop[1:],strict=True))]


def bracket(pts,d):
    """Dimensionless gauge interval and coefficients for the requested d, all rationals."""
    d=rat_list(d)
    require(len(d)==2,"two coordinates")
    if d==[0,0]:return dict(lo=ZERO,hi=ZERO,y=[ZERO]*24,cell=None)
    loop=pts+[opposite(p) for p in pts]+[pts[0]]
    for i,(a,b) in enumerate(zip(loop[:-1],loop[1:],strict=True)):
        x,z=a["u"][:2],b["u"][:2]
        s=cross(x,z)
        require(s>0,"orientation")
        A=cross(d,z)/s;C=cross(x,d)/s
        if min(A,C)<0:continue
        v=[A*q+C*r for q,r in zip(a["u"],b["u"],strict=True)]
        require(v[:2]==d,"interpolation")
        lo=max(abs(dot(p["l"],d)) for p in pts)
        hi=A+C
        require(0<lo<=hi,"gauge inverted")
        return dict(lo=lo,hi=hi,y=v[2:],cell=i)
    raise ArithmeticError("uncovered direction")


def fmt(pt):
    return dict(u=[str(v) for v in pt["u"]],l=[str(v) for v in pt["l"]],
            factor=str(pt["factor"]),core_hi=outward(pt["core_hi"]*10,True),
            outer_hi=outward(pt["outer_hi"]*10,True),score_lo=outward(pt["score"],False))


def parse(pt):
    return dict(u=rat_list(pt["u"]),l=rat_list(pt["l"]))


def record(ids,pts):
    arcs=fan(pts)
    worst=max(arcs)
    path=lambda k:ARCH/f"{k:03}.json"
    directions={"P":exact(LOCK)["d"],"R":[1,0],"Z":[0,1],"equal":[1,1],"opposed":[1,-1]}
    examples={}
    for key,d in directions.items():
        q=bracket(pts,d)
        n=up_sqrt(dot(d,d))
        examples[key]=dict(mm_lo=outward(10*dot(d,d)/n/q["hi"],False,7),
                           mm_hi=outward(10*n/q["lo"],True,7))
    return dict(proof_sha256=sha(LOCK),ids=ids,witnesses=[sha(path(i)) for i in ids],
                inner=[fmt(x) for x in pts],rays=2*len(pts),
                bounds=dict(core_mT="0.60",outer_mT="9.50",peak_mm="29"),
                worst_ratio_hi=outward(worst[0],True,9),worst_arc=worst[2],
                examples=examples,gate=worst[0]<=Q(101,100))


def check(p=None):
    saved=read(INDEX)
    ids=saved["ids"]
    if p is None:p=package()
    points=[validate(p,exact(ARCH/f"{i:03}.json")) for i in ids]
    require(saved==record(ids,points),"different directional certificate")
    print(saved["rays"],saved["worst_ratio_hi"],saved["examples"],"pass",saved["gate"])
    return saved
