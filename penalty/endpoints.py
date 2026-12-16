"""BC. A two-equilibrium estimate using only the endpoint geometry and profiles.

See the paper, Section 3 and Appendix A for the precise smallness condition. There is no estimate of
that quantity from the ITER01 dimensions or the numerical equilibrium data.
The reduced 46 x 55 system and the exact left factors use the cylindrical route
of BB. All constants use induced norms of explicit finite maps. Q(i,e) is
embedded by an outward rational interval for the positive fourth root.
"""
import argparse
import json
from math import isqrt
from functools import lru_cache
import sympy as s
from exact_cylinder import fields
from witness.cylindrical import cylinder,params,CASES,DATA,mons
from paths import HERE,OUT,read,write,sha
from rigorous import require,Q,ZERO,ONE,outward,up_sqrt
from tube import I,box,rows,query,constants,power_bound,dot,lower_sqrt,SOURCE

LOCK_NOTE="fe5f9f26bd33f990010252ea08ff95a435b4a2a45f938b2e0b0e3de17602b500"  # historical metadata only, FORECAST_2026-12-16_BC
TARGET=OUT/"endpoints.json"
# Bounds at eta <= 1/10. Sum of absolute component Taylor coefficients.
ETA=Q(1,10)
J=Q(53,50)                 # (det - 1) / eta
A=Q(6,5)                   # (inverse determinant - 1) / eta
V=Q(5,4)                   # (strength ratio - 1) / eta


def check_majorants():
    require(1+ETA/2+ETA**2/6<=J and J*ETA<1,"Jacobian")
    require(J/(1-J*ETA)<=A,"inverse Jacobian")
    z=(1+J)/(1-J*ETA)
    # 1-sqrt(1-z*eta) <= V*eta.
    require(V*ETA<1 and z<=2*V-V**2*ETA,"field")
    require(29<=36*(1-ETA)**2,"axis relabeling")


def reduced(text,n):
    raw,keys=cylinder(text,n)
    row0=[(r,i,j) for r in range(5) for i,j in mons(4 if r==3 else 3)]
    ids=[j for j,(r,a,b) in enumerate(row0) if a+b<=(2 if r==0 else 3)]
    sel=[j for j,(r,a,b) in enumerate(keys) if a+b<=(4 if r==1 else 3)]
    left=[row0[j] for j in ids];right=[keys[j] for j in sel]
    matrix=raw.extract(ids,sel)
    require(matrix.shape==(46,55) and matrix.to_DM().rank()==46,"system rank")
    require(right[-12:]==[(4,i,j) for i,j in mons(3)]+[(0,0,0),(2,0,0)],"variables")
    L=matrix[:,:43].T.to_DM().nullspace().to_Matrix()
    require(L.shape==(3,46) and (L*matrix[:,:43]).is_zero_matrix,"hidden rank")
    require(L[:,-4:].is_zero_matrix,"third pressure order survives")
    return matrix,left,L


def disk(text,n):
    """The basis map of the twelve observed Cartesian columns, in Q(i,e)."""
    K,S,x,y,phi=fields(text)
    h,a,C,D,E,F,G,l,q,q1=params(text)
    def mul(u,v):
        return [sum((u[t]*v[i-t] for t in range(i+1)),S(0)) for i in range(4)]
    def add(*pairs):
        return [sum((vec[t]*v for v,vec in pairs),S(0)) for t in range(4)]
    rad={(0,0):[S(1),S(0),S(0),S(0)]}
    for i,j in mons(3)[1:]:
        rad[i,j]=mul(x,rad[i-1,j]) if i else mul(y,rad[i,j-1])
    a0=rad[0,0]
    # |B| / B_axis = I(W) sqrt(1+|grad W|^2)/(1+x)
    # through cubic order. The toroidal change phi-zeta begins at degree two.
    b=add((1,a0),((l*h+h*h)/2,rad[2,0]),((l*a+a*a)/2,rad[0,2]),
          ((l+3*h)*C,rad[3,0]),((l+h+2*a)*D,rad[1,2]))
    b=mul(b,add((1,a0),(-1,x),(1,rad[2,0]),(-1,rad[3,0])))
    b=mul(b,add((1,a0),(s.I*n,phi)))
    M=[]
    for i,j in mons(3):
        col=[]
        for t,p in enumerate(mul(b,rad[i,j])):
            require(all(abs(k)<=t and (t-k)%2==0 for k in p.c),"disk parity")
            for m in range(t%2,t+1,2):
                if m==0:col.append(p[0])
                else:col.extend([p[-m]+p[m],p[-m]-p[m]])
        M.append(col+[K.zero,K.zero])
    M.extend([[K.zero]*10+[K.one,K.zero],[K.zero]*11+[K.convert(s.I)]])
    return K,M


def lift(K,m,n):
    # Coefficient of Y in equation basis m, applied to column n.
    return sum((u*v for u,v in zip(m,n,strict=True) if u and v),K.zero)


def make_left(text,n,source):
    M,tags,L=reduced(text,n)
    K,C=disk(text,n)
    e=K.generator
    def coeff(c):return sum((e**k*s.Rational(v) for k,v in enumerate(c)),K.zero)
    H=[[coeff(t) for t in row] for row in source["rows"]]
    require(e**4==K.convert(s.Rational(source["e4"])),"root")
    B=L*M[:,-12:]
    piv=B.to_DM().rref()[1]
    require(len(piv)==3,"observable rank")
    T=B[:,list(piv)].inv()*L
    mat=[[K.convert(z) for z in v] for v in T.tolist()]
    T=[]
    for hrow in H:
        full=[lift(K,hrow,v) for v in C]
        tr=[lift(K,[full[j] for j in piv],v) for v in zip(*mat)]
        for v,u in zip(M.T.tolist(),[K.zero]*43+full,strict=True):
            require(lift(K,tr,[K.convert(z) for z in v])==u,"exact factor")
        T.append(tr)
    h,i,j=zip(*[[H[a][b] for b in (3,6,7)] for a in range(3)])
    cr=[i[a-2]*j[a-1]-i[a-1]*j[a-2] for a in range(3)]
    w=[v*lift(K,cr,h).inverse() for v in cr]
    W=[lift(K,w,v) for v in zip(*H)]
    require(W[3]==K.one and not any(W[6:10]),"quadratic row")
    T.append([lift(K,w,v) for v in zip(*T)])
    require(all(not any(row[-4:]) for row in T),"drop pressure-3")
    # Last two values are kept for the geometric-axis change.
    return K,tags,[v+u[-2:] for v,u in zip(T,H+[W],strict=True)]


def code(a):
    q=[(str(i.x),str(i.y)) for i in reversed(a.rep.to_list())]
    return [[u,v] for u,v in q]


def rational(w):
    u=s.Rational(w)
    return Q(int(u.p),int(u.q))


def interval(K,E4):
    a=Q(E4)
    z=10**55
    l=isqrt(isqrt(int(a*z**4)))
    require(Q(l,z)**4<a<Q(l+1,z)**4,"need strict root brackets")
    e=I(Q(l,z),Q(l+1,z))
    @lru_cache(None)
    def square(x):
        p=I(0);q=I(0)
        for c in x.rep.to_list():
            p=p*e+rational(c.x)
            q=q*e+rational(c.y)
        return max(abs(p.a),abs(p.b))**2+max(abs(q.a),abs(q.b))**2
    return square


def operators(text,n,tags):
    """Each sparse matrix maps scalar, vector or tensor jet coefficients to rows."""
    x,y=s.symbols("x y");R=1+x
    h,a,C,D,E,F,G,l,q,q1=params(text)
    W=(h*x*x+a*y*y)/2+C*x**3+D*x*y*y+E*x**4+F*x*x*y*y+G*y**4
    Q0=q+q1*W
    M=(W.diff(y),1,-W.diff(x))
    loc={tag:j for j,tag in enumerate(tags)}
    P2=[x**i*y**j for i,j in mons(2)]
    P3=[x**i*y**j for i,j in mons(3)]
    # The physical row order is divergence, radial, vertical, toroidal, pressure.
    order=(1,3,2)
    def mul(f,out,degree=3):
        return [(loc[r,i,j],w) for r,g in out for (i,j),w in s.Poly(g*f,x,y).terms()
                if i+j<=degree and w]
    def cols(items):
        data={}
        for j,col in enumerate(items):
            for i,t in col:
                require((i,j) not in data,"duplicate coefficient")
                data[i,j]=t
        return s.SparseMatrix(46,len(items),data)
    # X = -2 (J-1) v - J v^2 is shared by volume and pressure.
    X=cols([mul(f,[(0,R),(4,R*Q0*R)],2) for f in P2])
    minors=cols([mul(f,[(0,R)],2) for f in P2])
    pressure=cols([mul(f,[(4,R**2)],2) for f in P2])
    m=cols([mul(f,[(i,R*v) for i,v in zip(order,M)]) for f in P3])
    S=cols([mul(f,[(i,R*v)]) for i in order for v in M for f in P3])
    C0=cols([mul(f,[(i,R)]) for i in order for f in P3])
    # Recover the six coefficients of t without knowing a radial covector.
    grad=cols([mul(f,[(1,R**2*W.diff(x)),(2,R**2*W.diff(y))]) for f in P2])
    require(grad.rank()==6,"degenerate flux gradient")
    left=(grad.T*grad).inv()*grad.T
    require(left*grad==s.eye(6),"covector inverse")
    def l1(M):
        return max(sum(abs(rational(x)) for x in col) for col in zip(*M.tolist()))
    gains=[l1(left*a) for a in (m,S,C0)]
    # c(0)=0. These matrices span R c.grad on t of degree <= 2.
    derivs=[]
    for f in P2[1:]:
        for op in (lambda g:R*g.diff(x),lambda g:s.I*n*g,lambda g:R*g.diff(y)):
            for g in P2:derivs.append(mul(f,[(4,op(g))],2))
    return [X,minors,pressure,m,S,C0,cols(derivs)],gains


def price(K,M,ops,gains,e4):
    square=interval(K,e4)
    # Norm of each map, l1 of complex input coefficients to Euclidean rows.
    def op_norm(op):
        vals=[ZERO,ZERO]
        for j in range(op.cols):
            nonzero=[(i,K.convert(v)) for i,v in colmap[j]]
            zv=[square(sum((row[i]*v for i,v in nonzero),K.zero)) for row in M]
            vals=[max(vals[0],sum(zv[:3])),max(vals[1],zv[3])]
        return [up_sqrt(v,22) for v in vals]
    norms=[]
    for op in ops:
        colmap=[[] for _ in range(op.cols)]
        for (i,j),v in op.todok().items():colmap[j].append((i,v))
        norms.append(op_norm(op))
    C=(1+A*ETA)*(2+ETA)
    t=2*(A*gains[0]+C*gains[1]+(A+C)*ETA*gains[2])
    weights=[2*(2*J*V+(1+J*ETA)*V**2),2*(Q(1,2)+ETA/6),2*J,
             2*(V**2+A),2*(2*A+1+A*ETA),2*(A+C),t]
    # Each harmonic amplitude is twice its complex Fourier coefficient. The
    # pressure transport of t needs no extra factor 2 since c is axisymmetric.
    # Axis relabeling uses the Frobenius norm of the axis block.
    axis=[up_sqrt(sum(square(v) for row in part for v in row[-2:]),22) for part in (M[:3],M[3:])]
    raw=[sum(c*r[j] for c,r in zip(weights,norms,strict=True)) for j in range(2)]
    upper=[v+6*w for v,w in zip(raw,axis,strict=True)]
    tell=lambda x:outward(x,True,13)
    return dict(order=["volume_pressure","minors","delta_Q","field","strain","profile","t"],
            gains=[[tell(v) for v in row] for row in norms],forcing_hi=list(map(tell,weights)),
            t_recovery=list(map(tell,gains)),D_Frobenius_hi=list(map(tell,axis)),
            label_hi=list(map(tell,raw)),geometric_hi=list(map(tell,upper)))


def run(save=False):
    if save:require(not TARGET.exists(),"prior BC")
    check_majorants()
    src=read(SOURCE)
    res={}
    for name,n in CASES:
        lab=f"{name}-{n}"
        text=DATA[name]
        K,tags,T=make_left(text,n,src[lab])
        a,b=operators(text,n,tags)
        cert=price(K,T,a,b,src[lab]["e4"])
        res[lab]=dict(**cert,left_and_drive=[[code(v) for v in row] for row in T])
        print(lab,"PASS 46x55, 43+3, 165 factor entries, t3 absent, C3,C2",cert["geometric_hi"],flush=True)
    obj=dict(registration=LOCK_NOTE,algebra=sha(SOURCE),bound=str(ETA),cases=res)
    if save:write(TARGET,obj)
    else:require(read(TARGET)==obj,"changed endpoint certificate")
    return obj


def estimate(name,d,eta,R,p,rem,L=None,labels=False):
    require(0<=eta<=ETA and len(d)==2 and min(R,p)>0,"invalid local inputs")
    obj=read(TARGET)
    require(LOCK_NOTE==obj["registration"] and sha(SOURCE)==obj["algebra"],"inputs")
    val=obj["cases"][name]
    C3,C2=map(Q,val["label_hi" if labels else "geometric_hi"])
    c3,c2=C3*eta**2,C2*eta**2
    data=rows(name)
    out=query(data,d,c3,R,p,rem,L)
    short=data[2];u=dot(short[-2:],d)
    budget=min(c2,constants(data,p,R)[2]*c3)
    driven=max(ZERO,u.a,-u.b)
    f=max(ZERO,driven-budget)/constants(data,p,R)[0]
    B,t=power_bound(f,2,R,p,Q(out["remainder_coefficient"]))
    out.update(quadratic_residual_hi=outward(budget,True,28),
               direct_2=dict(RMS_lo=outward(B,False,24),test_radius=str(t)),
               RMS_lo=outward(max(B,Q(out["RMS_lo"])),False,24),
               eta=str(eta),axis_convention="label" if labels else "geometric")
    return out


if __name__=="__main__":
    if not __debug__:raise RuntimeError("no -O")
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--save",action="store_true")
    ap.add_argument("--case")
    ap.add_argument("--eta",type=Q)
    ap.add_argument("--axis",nargs=2,type=Q)
    ap.add_argument("--R",type=Q)
    ap.add_argument("--p",type=int)
    ap.add_argument("--M",type=Q)
    ap.add_argument("--analytic",type=Q)
    ap.add_argument("--labels",action="store_true")
    ap._negative_number_matcher=__import__("re").compile(r"^-(?:[0-9]+/[0-9]+|[0-9]*\.?[0-9]+(?:[eE][-+]?[0-9]+)?)$")
    v=ap.parse_args()
    if v.case:
        if v.save or None in [v.axis,v.eta,v.R,v.p,v.M]:ap.error("supply --axis --eta --R --p --M")
        print(json.dumps(estimate(v.case,v.axis,v.eta,v.R,v.p,v.M,v.analytic,v.labels),indent=2))
    else:
        if any(x is not None for x in [v.eta,v.axis,v.R,v.p,v.M,v.analytic]) or v.labels:
            ap.error("choose a case for queries")
        run(v.save)
