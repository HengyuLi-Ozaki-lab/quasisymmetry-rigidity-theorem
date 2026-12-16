"""BH and BI. Can more than one analytic scale force visibility?

BH shows that interchanging the individual minima fails. BI gives two fixed,
finite disk polynomials, one of which works for *every* scale simultaneously
whenever the observations are explained by the same analytic function.
All bounds use rational enclosures; the optional floating search is absent.
"""
import argparse
from analytic_price import (I,F,Q,f,rat,ZERO,ONE,outward,CHANNELS,W,BASE,OUT,DEST,SOURCE,
    require,read,write,sha,exact,HERE,bounds,up_sqrt,size,interval,div,sq,sqrt,solve3,
    dot,design,validate,build_S,inverse,fd,imat,name_input,TARGET)
from analytic_cover import FILE,coeffs,norm

BH_NOTE="f723cce81a6ff2784ee31ca32d8f98eab09f3a0928d55f39fcbde81b62198807"  # historical metadata only, FORECAST_2026-12-17_BH
BI_NOTE="57aee98fe7ca706131a3a095039c91eeb667fd432cdb538f73b809d886ffe6df"  # historical metadata only, FORECAST_2026-12-17_BI
RECORD=DEST/"joint.json"
SWITCH=Q(8)
THRESH=Q(17,10**9)
GOAL=Q(2)


def matrices(doc):
    r,d,z=validate(doc,SWITCH)
    D=design(r,SWITCH,doc["case"])
    x,a,b=D["x"],D["x0"],D["B"]
    n=len(x)
    require(n==12 and (r[-1]+r[0])/(r[-1]-r[0])==Q(19,11),"use the registered window")
    p=coeffs(x,a)
    deriv=sum(b/(a-u) for u in x)
    # Companion polynomial (x-x0) p, same roots and a different derivative.
    other=[F(0)]*(n+2)
    for j,w in enumerate(p):
        other[j]-=a*w
        if j:
            other[j-1]+=w/2
            other[j+1]+=w/2
        else:other[1]+=w
    y=[[f(t)/u**abs(m) for t,u in zip(v,D["k"],strict=True)]
       for m,v in zip(CHANNELS,zip(*z),strict=True)]
    return D,d,y,(p,other),[(F(1),deriv),(F(0),b)]


def polynomial(D,d,poly,jet,deg):
    """Minimum at ellipse 3 among annihilating polynomials of degree deg."""
    require(deg in (12,13),"degree")
    p=deg-11
    tags=poly[:p];J=jet[:p]
    G=[[sum(a*b*9**k for k,(a,b) in enumerate(zip(row,col))) for row in tags] for col in tags]
    U=inverse(G)
    V=[[fd([fd(c,t) for t in U],b) for b in zip(*J)] for c in zip(*J)]
    M=build_S(D,[V]*7)
    rhs=imat(D["D"],d)
    alpha=solve3(M,rhs)
    coeff=[]
    for C,w in zip(D["C"],W,strict=True):
        h=imat(list(zip(*C)),alpha)
        t=[dot([interval(v) for v in row],h) for row in [a[:len(h)] for a in J]]
        amps=[interval(-dot([interval(v) for v in b],t)*(1/w)) for b in U]
        coeff.append([interval(dot(amps,[interval(row[i]) if i<len(row) else I(0) for row in tags]))
                 for i in range(deg+1)])
    eq=rhs[:]
    for col,C in zip(coeff,D["C"],strict=True):
        y=[]
        for x in [*D["x"],D["x0"]]:
            c=I(0);g=I(0);v=I(0);j=I(0)
            # Clenshaw value and z derivative, x = x0 + B z.
            for z in reversed(col[1:]):
                c,g,v,j=c*rat(2*x)-g+z,c,c*rat(2*D["B"])+v*rat(2*x)-j,v
            val=c*rat(x)-g+col[0]
            slope=c*rat(D["B"])+v*rat(x)-j
            if x==D["x0"]:y=[val,slope][:len(C[0])]
            else:require(val.sign()==0,"vanishing polynomial")
        eq=[v+t for v,t in zip(eq,imat(C,y),strict=True)]
    require(all(q.sign()==0 for q in eq),"polynomial does not lift the axis")
    require((curve(coeff,Q(3)).a**2)<=dot(rhs,alpha).b and
            curve(coeff,Q(3)).b**2>=dot(rhs,alpha).a,"polynomial norm")
    return coeff


def curve(co,lam):
    return sqrt(sum((sq(v)*(W[i]*lam**(2*j)) for i,row in enumerate(co) for j,v in enumerate(row)),I(0)))


def cheb(x,b,n):
    a=[F(1),x];v=[F(0),b]
    for j in range(2,n):
        v.append(2*b*a[-1]+2*x*v[-1]-v[-2])
        a.append(2*x*a[-1]-a[-2])
    return a,v


def tail_rows(D,d,data,p,jet):
    # Weighted suffixes at the critical parameter q. Values at the axis at
    # q are evaluated on polynomials only, never on an infinite series.
    q=F(19,11);n=12;nu=f(SWITCH)
    U=inverse_vandermonde(D["x"])
    axis=cheb(D["x0"],D["B"],n+1)
    h0=imat(D["D"],d)
    L=[[a*b for a in jet] for b in jet]
    S=build_S(D,[L]*7)
    beta=sqrt(dot(h0,solve3(S,h0)))
    out=[]
    for k in range(n+1):
        w=[(q**(2*j)*a if j>=k else F(0)) for j,a in enumerate(p)]
        mass=fd(p,w)
        require(mass>0,"positive suffix")
        ell=[fd(row,w)/mass for row in zip(*U)]
        # M maps node values to a degree-12 polynomial orthogonal to p
        # with respect to just this suffix of the coefficient sequence.
        poly=[[v-a*b for v,b in zip(row,ell)] for row,a in zip(U,p)]
        T=[[fd(v,col) for col in zip(*poly)] for v in axis]
        for j in range(n+1):
            x=[cheb(r,F(0),n+1)[0][j] for r in D["x"]]
            for v,z,l in zip(axis,T,jet):
                require(v[j]-fd(z,x)==l*w[j]/mass,"suffix projection")
        h=h0[:]
        for C,y in zip(D["C"],data,strict=True):
            b=[interval(fd(row,y)) for row in T[:len(C[0])]]
            h=[interval(a+u) for a,u in zip(h,imat(C,b),strict=True)]
        alpha=solve3(S,h)
        B=dot(alpha,h)
        u=sqrt(B)
        # Norm of C(I-M S) on j>=13 with high-tail scale lambda=8.
        J,Z,K=D["base"],D["Z"],D["K"]
        r=sum(wi**2/nu**(2*j) for j,wi in enumerate(w))/mass**2
        H=[[(J[i][j]-fd(Z[i],T[j])-fd(Z[j],T[i])+
               fd([fd(row,T[i]) for row in K],T[j])-r*jet[i]*jet[j])*nu**26
              for j in range(2)] for i in range(2)]
        require(H[0][0]>0 and H[0][1]==H[1][0] and H[0][0]*H[1][1]>H[0][1]**2,"tail moment")
        A=build_S(D,[H]*7)
        cost=sqrt(dot(alpha,imat(A,alpha)))
        remain=B.a-THRESH*cost.b
        lower=remain/(u.b*beta.b)
        # Equal per-surface radius in the angular norm. Axis is held fixed.
        prices=[ZERO]*n
        for m,om,C in zip(CHANNELS,W,D["C"],strict=True):
            g=imat(list(zip(*C)),alpha)
            for i in range(n):
                v=dot(g,[interval(row[i]) for row in T[:len(g)]])*rat(1/D["k"][i]**abs(m))
                prices[i]+=size(v)**2/om
        loss=sum(up_sqrt(z,60) for z in prices)
        require(min(remain,norm(alpha),loss)>0,"nonpositive margin")
        out.append(dict(k=k,base=bounds(beta),projection=bounds(u),tail_loss_hi=outward(cost.b,True,32),
                        ratio_lo=outward(lower,False,15),margin_lo=outward(remain-GOAL*u.b*beta.b,False,40),
                        chi_loss_hi=outward(norm(alpha),True,36),error_loss_hi=outward(loss,True,36)))
    return out


def inverse_vandermonde(points):
    """Inverse of T_j(x_i) through degree 11. Matrix is nonsymmetric."""
    n=len(points)
    src=[cheb(v,F(0),n)[0] for v in points]
    vals=[r+[F(int(i==j)) for j in range(n)] for i,r in enumerate(src)]
    for i in range(n):
        pv=vals[i][i];require(pv,"Vandermonde singular")
        vals[i]=[x/pv for x in vals[i]]
        for j in range(n):
            if j!=i:
                t=vals[j][i]
                vals[j]=[a-t*b for a,b in zip(vals[j],vals[i],strict=True)]
    return [row[n:] for row in vals]+[[F(0)]*n]


def small(D,co,doc):
    """Unfitted node predictions of a specific polynomial; source already seen."""
    out={}
    scale=Q(doc["B_axis_T"])*10**6
    record=exact(OUT/"blind801/shaped/summary.json")
    require(doc["source"]==sha(OUT/"blind801/shaped/summary.json"),"archive")
    for r in (Q(".04"),Q(".06")):
        h=r/Q(doc["rho"][-1])
        x=D["x0"]+D["B"]*f(h*h)
        y=cheb(x,F(0),len(co[0]))[0]
        v=[dot(a,[interval(t) for t in y])*(h**abs(m)*scale) for m,a in zip(CHANNELS,co,strict=True)]
        z0=record["B1_T"][record["rhos"].index(r)]
        z=[I(z0[record["ms"].index(m)]*10**6) for m in CHANNELS]
        angular=lambda a:bounds(sqrt(dot([sq(t) for t in a],W)),12)
        out[str(r)]=dict(model_uT=[bounds(t,12) for t in v],archive_uT=[bounds(t,12) for t in z],
              archive_norm_uT=angular(z),model_norm_uT=angular(v),residual_uT=angular([a-b for a,b in zip(v,z)]))
    return out


def verify_scale(doc,co):
    prior=read(FILE)["proof"]["P"]
    require(prior["source"]==sha(DEST/"P.json") and doc==read(DEST/"P.json"),"P")
    a=Q(19,11);tr=[]
    for u in prior["cover"]:
        require(Q(u["left"])==a,"gap in BG")
        a=Q(u["right"])
        z=curve(co,a)
        low=Q(u["fit_lo"])
        tr.append(dict(left=u["left"],right=u["right"],ratio_lo=outward(low/z.b,False,15),
                  margin_lo=outward(low-GOAL*z.b,False,32),chi_loss_hi=u["row_loss_hi"],
                  error_loss_hi=u["surface_loss_hi"]))
        if a==SWITCH:break
    require(a==SWITCH,"missing tail")
    return tr


def budgets(objs):
    chi=min(Q(row["margin_lo"])/Q(row["chi_loss_hi"]) for row in objs if Q(row["chi_loss_hi"])>0)
    dz=min(Q(row["margin_lo"])/Q(row["error_loss_hi"]) for row in objs if Q(row["error_loss_hi"])>0)
    require(min(chi,dz)>0,"price ratio below goal")
    return dict(chi=outward(chi,False,30),surface=outward(dz,False,30))


def run(save=False):
    if save:require(not RECORD.exists(),"prior BI")
    doc=name_input("P")
    D,d,y,p,J=matrices(doc)
    v=polynomial(D,d,p,J,12)
    u=polynomial(D,d,p,J,13)
    orig=read(TARGET)["prices"]["P_5/2"]["fit"]
    simple=bounds(curve(v,Q(5,2)))
    require(Q(simple[0])>Q(orig[1]),"expected BH counterexample")
    low=tail_rows(D,d,y,p[0],J[0])
    smallscales=verify_scale(doc,u)
    l=min(Q(rec["ratio_lo"]) for rec in low)
    h=min(Q(rec["ratio_lo"]) for rec in smallscales)
    tail=THRESH*SWITCH**13/curve(u,SWITCH).b
    budget=budgets(low+smallscales)
    require(min(l,h,tail)>=GOAL,"two-polynomial bound")
    prepare=lambda z:dict(coeff=[[bounds(t,35) for t in row] for row in z],inner=small(D,z,doc))
    rec=dict(BH=BH_NOTE,BI=BI_NOTE,cover=sha(FILE),kernel=sha(TARGET),goal=str(GOAL),
             switch=str(SWITCH),threshold=str(THRESH),irreducible_degree12_at_5_2=simple,fit_at_5_2=orig,
             degree12=prepare(v),degree13=prepare(u),low_tail=low,small_scales=smallscales,
             min_ratio=[outward(z,False,13) for z in (l,h,tail)],margins=budget,
             per_surface_nT=outward(Q(budget["surface"])*Q(doc["B_axis_T"])*10**9,False,14))
    if save:write(RECORD,rec)
    else:require(read(RECORD)==rec,"joint witnesses changed")
    print("BH failed single polynomial at 5/2",simple,"fit",orig)
    print("BI PASS 13 suffixes,",len(smallscales),"finite scale intervals and one tail. Ratios",rec["min_ratio"])
    print("single budgets chi or nT",budget["chi"],rec["per_surface_nT"])
    for j in ("degree12","degree13"):
        for r,row in rec[j]["inner"].items():
            print(j,r,"uT model / archive / discrepancy",*[row[k][0] for k in ("model_norm_uT","archive_norm_uT","residual_uT")])
    return rec


if __name__=="__main__":
    if not __debug__:raise RuntimeError("no -O")
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--save",action="store_true")
    ap.add_argument("--chi",type=Q)
    ap.add_argument("--per-surface-nT",type=Q)
    a=ap.parse_args()
    if a.chi is not None or a.per_surface_nT is not None:
        require(not a.save and None not in (a.chi,a.per_surface_nT) and min(a.chi,a.per_surface_nT)>=0,
                "both error bounds required")
        cert=read(RECORD)
        e=a.per_surface_nT/(10**9*Q(name_input("P")["B_axis_T"]))
        ok=all(Q(v["margin_lo"])>=a.chi*Q(v["chi_loss_hi"])+e*Q(v["error_loss_hi"])
               for v in cert["small_scales"]+cert["low_tail"])
        print("joint indistinguishability, factor >= 2" if ok else "undecided")
    else:run(a.save)
