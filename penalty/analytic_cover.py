"""BG. Check a whole continuum of analytic norms, including both open tails.

The lower and upper endpoints refer to *different tasks*. Lower: interpolate
the observed spectrum and meet the three constraints. Upper: erase all twelve
signatures at the same axis while meeting exactly the three constraints. No
claim that any extremal function lifts to an equilibrium. See the paper, Sections 5 to 7.
"""
from functools import lru_cache
import argparse
from analytic_price import (Q,F,f,rat,ZERO,ONE,interval,I,DIG,
    imat,solve3,SOURCE,bounds,FMT,W,CHANNELS,DEST,TARGET,sha,
    require,outward,dot,least,design,validate,product_set,build_S,fd,up_sqrt,
    size,sqrtlo,sqrt,kernel,inverse,name_input,HERE,read,write)

LOCK_NOTE="e975bf0cf140a3ff21b9f09fb823bb7af4e9bae7066ff6e5bfa5d927c90280df"  # historical metadata only, FORECAST_2026-12-17_BG
FILE=DEST/"continuum.json"
CODES=("P",)


def norm(x):
    return up_sqrt(sum(size(a)**2 for a in x),DIG)


def change(D,S):
    # Operator norm of axis to exact zero-data minimum-norm solution,
    # upper bounded by the Frobenius norm.
    v=sum((dot(q,solve3(S,q)) for q in zip(*D["D"])),I(0))
    return sqrt(v).b


def coeffs(points,start):
    """First-kind coefficients of product (x-x_i)/(start-x_i)."""
    a=[F(1)]
    for p in points:
        b=[F(0)]*(len(a)+1)
        for j,c in enumerate(a):
            b[j]-=c*p
            if j:b[j-1]+=c/2;b[j+1]+=c/2
            else:b[j+1]+=c
        a=[z/(start-p) for z in b]
    for u in [*points,start]:
        v=w=F(0)
        for t in a[:0:-1]:
            v,w=2*u*v-w+t,v
        require(a[0]+u*v-w==(u==start),"polynomial root")
    return a


def lower_witness(D,S,g,b,weights,shift=ZERO):
    ell=solve3(S,g)
    s=sqrt(dot(g,ell)+shift)
    require(s.a>0,"zero witness")
    a=norm(imat(list(zip(*D["D"])),ell))/s.a
    q=norm(ell)/s.a
    e=weights(ell)/s.a
    return (s.a,a,q,e)


def endpoint(doc,lam):
    r,d,b=validate(doc,lam);lab=doc["case"]
    D=design(r,lam,lab)
    base,hide,obs,q,w=least(doc,lam,True)
    B,T,_,S=product_set(r,lam,lab)
    # The axis derivative of fit can also be bounded by the whole hide map.
    # Evaluating its actual directional support yields a tighter certificate.
    g=imat(D["D"],d)
    for m,C,y in zip(CHANNELS,D["C"],zip(*b),strict=True):
        z=[f(t)/u**abs(m) for t,u in zip(y,D["k"],strict=True)]
        v=[interval(fd(row,z)) for row in T[:len(C[0])]]
        g=[interval(a+x) for a,x in zip(g,imat(C,v),strict=True)]
    a=solve3(S,g)
    dotAxis=norm(imat(list(zip(*D["D"])),a))
    require(obs.a>0,"fit vanished")
    return (obs.a,dotAxis/obs.a,q/obs.a,sum(w)/obs.a),(hide.b,change(D,S))


def first(doc,q):
    """Samples alone have a nonsingular kernel even at q, no positions at the axis."""
    r=list(map(Q,doc["r"]));z=[[Q(t) for t in u] for u in doc["observations"]]
    k=[f(t/r[-1]) for t in r]
    require(q==(r[-1]+r[0])/(r[-1]-r[0]),"leftmost ellipse")
    x=[1-2*(1-u*u)/(1-k[0]**2) for u in k]
    B=inverse([[kernel(u,v,1/f(q)**2) for u in x] for v in x])
    value=F(0);weights=[ZERO]*len(x)
    for m,w,y in zip(CHANNELS,W,zip(*z),strict=True):
        z0=[f(t)/u**abs(m) for t,u in zip(y,k,strict=True)]
        grad=[f(w)*fd(row,z0) for row in B]
        value+=fd(grad,z0)
        for i,t in enumerate(grad):weights[i]+=rat(t/k[i]**abs(m))**2/w
    s=sqrtlo(rat(value))
    require(s>0,"samples zero")
    return s,ZERO,ZERO,sum(up_sqrt(w,DIG) for w in weights)/s


def infinity(doc,lam):
    """Both sides scale with (lambda/lam)^N. The numerator uses a functional
    annihilating every degree < N, the denominator a degree N zero polynomial.
    """
    r,d,b=validate(doc,lam)
    D=design(r,lam,doc["case"])
    x,o,B=D["x"],D["x0"],D["B"]
    g=imat(D["D"],d)
    p=coeffs(x,o)
    deriv=sum(B/(o-u) for u in x)
    alpha=[F(1),deriv]
    poly=interval(sum(a*a*f(lam)**(2*j) for j,a in enumerate(p)))
    # Direct value/derivative length-2 vector of the vanishing polynomial.
    S=build_S(D,[[[u*v for u in alpha] for v in alpha]]*7)
    bound=sqrt(poly*dot(g,solve3(S,g))).b
    axis=sqrt(poly).b*change(D,S)
    # L maps nodal values to the value and derivative at the origin of the
    # degree N-1 interpolant. x=o at the axis. B is dx/dz.
    a=[];v=[]
    for u in x:
        co=F(1)
        for w in x:
            if w!=u:co*=(o-w)/(u-w)
        a.append(co);v.append((deriv-B/(o-u))*co)
    L=[a,v]
    for j in range(len(x)):
        val=[u**j for u in x]
        require(fd(L[0],val)==o**j and fd(L[1],val)==j*B*o**(j-1),"annihilator")
    K,Z=D["K"],D["Z"]
    J=[[D["base"][i][j]-fd(Z[i],L[j])-fd(Z[j],L[i])+fd([fd(row,L[i]) for row in K],L[j])
            for j in range(2)] for i in range(2)]
    require(J[0][0]>0 and J[0][1]==J[1][0] and J[0][0]*J[1][1]>J[0][1]**2,"tail kernel")
    T=build_S(D,[J]*7)
    allpowers=[]
    for m,C,y in zip(CHANNELS,D["C"],zip(*b),strict=True):
        rad=[u**abs(m) for u in D["k"]]
        z=[f(t)/u for t,u in zip(y,rad,strict=True)]
        u=imat(C,[interval(fd(row,z)) for row in L[:len(C[0])]])
        g=[interval(v+w) for v,w in zip(g,u,strict=True)]
        allpowers.append(rad)
    def data_weights(ell):
        prices=[ZERO]*len(r)
        for C,w,rad in zip(D["C"],W,allpowers,strict=True):
            a=imat(list(zip(*C)),ell)
            for i in range(len(r)):
                grad=dot(a,[interval(row[i]) for row in L[:len(a)]])*rat(1/rad[i])
                prices[i]+=size(grad)**2/w
        return sum(up_sqrt(z,DIG) for z in prices)
    return lower_witness(D,T,g,b,data_weights),(bound,axis)


def points():
    return [Q(2**k*j,64) for k in range(1,4) for j in range(64,128)]+[Q(16)]


def cell(left,right,low,high):
    fit,df,q,ef=low
    hide,dh=high
    require(min(fit,hide)>0 and min(df,dh,q,ef)>=0,"signs")
    # Support slope for fit with simultaneous errors; exact feasible cover for hiding.
    info=dict(fit_lo=outward(fit,False,24),hide_hi=outward(hide,True,24),
        axis_loss_hi=outward(df,True,16),axis_hide_hi=outward(dh,True,16),
        row_loss_hi=outward(q,True,16),surface_loss_hi=outward(ef,True,16))
    info["ratio_lo"]=outward(Q(info["fit_lo"])/Q(info["hide_hi"]),False,12)
    return dict(left=str(left),right=str(right) if right is not None else "infinity",**info)


def tolerance(cover,beta):
    values=[None]*3
    for z in cover:
        gap=Q(z["fit_lo"])-beta*Q(z["hide_hi"])
        require(gap>0,"no margin")
        for j,cost in enumerate((Q(z["axis_loss_hi"])+beta*Q(z["axis_hide_hi"]),
                                 Q(z["row_loss_hi"]),Q(z["surface_loss_hi"]))):
            if cost and (values[j] is None or gap<values[j]*cost):values[j]=gap/cost
    return [Q(outward(v,False,32)) for v in values]


def ratio(cover,d,chi,e):
    require(min(d,chi,e)>=0,"negative errors")
    return max(ZERO,min((Q(z["fit_lo"])-d*Q(z["axis_loss_hi"])-chi*Q(z["row_loss_hi"])-e*Q(z["surface_loss_hi"]))
              /(Q(z["hide_hi"])+d*Q(z["axis_hide_hi"])) for z in cover))


def certify(doc):
    r=list(map(Q,doc["r"]))
    a=(r[-1]+r[0])/(r[-1]-r[0])
    v=first(doc,a)
    trace=[]
    for i,t in enumerate(points()):
        w,h=endpoint(doc,t)
        row=cell(a,t,v,h)
        trace.append(row)
        if not i%24:print("ellipse",t,"interval ratio",row["ratio_lo"],flush=True)
        v,a=w,t
    trace.append(cell(a,None,*infinity(doc,a)))
    return trace


def run(save=False):
    if save:require(not FILE.exists(),"prior BG")
    ans={}
    for code in CODES:
        doc=name_input(code)
        require(sha(DEST/(code+".json"))==read(TARGET)["inputs"][code] and read(DEST/(code+".json"))==doc,"inputs")
        trace=certify(doc)
        v,j=min((Q(z["ratio_lo"]),k) for k,z in enumerate(trace))
        require(v<=ratio(trace,ZERO,ZERO,ZERO),"rounding direction")
        useful={}
        print(code,len(trace),"minimum lower",float(v),"at",trace[j]["left"],"tail",trace[-1]["ratio_lo"],flush=True)
        for beta in [1,2,3,4]:
            if v<=beta:continue
            u,c,e=tolerance(trace,beta)
            require(ratio(trace,u/3,c/3,e/3)>=beta,"joint accounting")
            useful[str(beta)]=dict(relative=beta,axis=str(u),chi=str(c),per_surface=str(e),
               axis_um=outward(u*Q(doc["R_axis_m"])*10**6,False,12),
               per_surface_nT=outward(e*Q(doc["B_axis_T"])*10**9,False,12))
            print("ratio",beta,"separate errors (axis um, row norm, each surface nT)",
                   useful[str(beta)]["axis_um"],float(c),useful[str(beta)]["per_surface_nT"])
        ans[code]=dict(source=sha(DEST/(code+".json")),cover=trace,
                   ratio_lo=outward(v,False,12),first_min=j,margins=useful)
    summary=dict(registration=LOCK_NOTE,kernel=sha(TARGET),proof=ans)
    if save:write(FILE,summary)
    else:require(summary==read(FILE),"cover has changed")


if __name__=="__main__":
    if not __debug__:raise RuntimeError("no -O")
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--save",action="store_true")
    ap.add_argument("--axis-um",type=Q)
    ap.add_argument("--chi",type=Q)
    ap.add_argument("--per-surface-nT",type=Q)
    v=ap.parse_args()
    if any(a is not None for a in (v.axis_um,v.chi,v.per_surface_nT)):
        if v.save or None in [v.axis_um,v.chi,v.per_surface_nT]:ap.error("provide three joint bounds")
        doc=name_input("P")
        z=ratio(read(FILE)["proof"]["P"]["cover"],v.axis_um/(10**6*Q(doc["R_axis_m"])),
                v.chi,v.per_surface_nT/(10**9*Q(doc["B_axis_T"])))
        print("uniform ratio lower",outward(z,False,12),"forces indistinguishability" if z>=1 else "undecided")
    else:run(v.save)
