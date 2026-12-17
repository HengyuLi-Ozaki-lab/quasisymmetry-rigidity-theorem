"""Independent rational verifier. Decisions use integers and fractions only.

No NumPy, solver, BLAS, polynomial library, or floating-point trig is needed to
check the final inequalities. A rational parametrization chooses dual atoms.
"""
from fractions import Fraction as Q
from math import comb, isqrt
import json
from pathlib import Path

ZERO = Q(0)
ONE = Q(1)
CORE100 = tuple(range(8,31,2))
OUTER100 = tuple(range(30,41,2)) + tuple(range(45,96,5))


def require(condition, why):
    if not condition:
        raise ArithmeticError(why)


def exact(path):
    return json.loads(Path(path).read_text(), parse_float=Q)


def dot(a,b):
    return sum((v*w for v,w in zip(a,b,strict=True)),ZERO)


def up_sqrt(t, p=25):
    require(t>=0,"negative radicand")
    n=10**p
    u=isqrt(t.numerator*n*n // t.denominator)
    return Q(u+int(u*u*t.denominator!=t.numerator*n*n), n)


def outward(t, upper, digits=12):
    n=10**digits
    k=-((-t*n)//1) if upper else (t*n)//1
    return ("-" if k<0 else "")+f"{abs(k)//n}.{abs(k)%n:0{digits}d}"


def add(*terms):
    out=[ZERO]*max(map(len,terms))
    for a in terms:
        for j,v in enumerate(a): out[j]+=v
    return out


def mul(a,b):
    out=[ZERO]*(len(a)+len(b)-1)
    for j,v in enumerate(a):
        for k,w in enumerate(b): out[j+k]+=v*w
    return out


def times(c,a):
    return [v*c for v in a]


def sq(a):
    return mul(a,a)


def positive(a, max_depth=36):
    """Convert the power basis on [-1,1] to Bernstein on [0,1], bisect adaptively."""
    n=len(a)-1
    # t=2u-1
    p=[sum((a[j]*comb(j,k)*(-1)**(j-k)*2**k for j in range(k,n+1)),ZERO) for k in range(n+1)]
    bern=[sum((p[k]*Q(comb(j,k),comb(n,k)) for k in range(j+1)),ZERO) for j in range(n+1)]
    stack=[(bern,0)]
    blocks=level=0
    while stack:
        b,d=stack.pop()
        if min(b)>0:
            blocks+=1
            level=max(level,d)
            continue
        require(min(b[0],b[-1])>0,"cap violated or strict slack unavailable")
        require(d<max_depth,"Bernstein subdivision inconclusive")
        left,right=[b[0]],[b[-1]]
        while len(b)>1:
            b=[(v+w)/2 for v,w in zip(b[:-1],b[1:],strict=True)]
            left.append(b[0])
            right.append(b[-1])
        stack.extend([(left,d+1),(right[::-1],d+1)])
    return [blocks,level]


def labels(modes):
    labels=[tuple(m) for m in modes]
    require(len(set(labels))==len(labels),"duplicate mode")
    for k,m,j in labels:
        require(k in ("R","Z") and isinstance(m,int) and j==(1 if (k=="R")== (m>=0) else -1),
                "bad boundary basis")
    return labels


def continuous(x,modes,cap):
    """Strictly bound the maximum displacement over *both* angles for one toroidal sector."""
    modes=labels(modes)
    require(cap>0,"nonpositive cap")
    N=max(abs(m) for _,m,_ in modes)
    T,U=[[ONE],[ZERO,ONE]],[[ONE],[ZERO,Q(2)]]
    for i in range(2,N+1):
        for polys in (T,U):
            polys.append(add([ZERO]+times(2,polys[-1]),times(-1,polys[-2])))
    # P = [[a, sin(theta) b], [sin(theta) c, d]].
    parts=[[ZERO] for _ in range(4)]
    for v,(k,m,j) in zip(x,modes,strict=True):
        i=2*int(k=="Z")+int(j<0)
        parts[i]=add(parts[i],times(v,T[m] if m>=0 else U[-m-1]))
    a,b,c,d=parts
    h=[ONE,ZERO,-ONE]
    z=cap*cap
    aa=add([z],times(-1,add(sq(a),mul(h,sq(c)))))
    dd=add([z],times(-1,add(sq(d),mul(h,sq(b)))))
    det=add(mul(aa,dd),times(-1,mul(h,sq(add(mul(a,b),mul(c,d))))))
    return [positive(aa),positive(det)]


def circle(A,B):
    """A,B rational parameters, usually coarse half-angle coordinates."""
    A,B=Q(A),Q(B)
    r=A*A+B*B
    require(r>0,"zero circle parameter")
    return (A*A-B*B)/r, 2*A*B/r


def atom(modes,parameters):
    """A linear lower support for the maximum displacement. All arguments are integers."""
    require(len(parameters)==6 and all(isinstance(k,int) for k in parameters),"bad atom")
    c,s=circle(*parameters[:2])
    a,b=circle(*parameters[2:4])
    u,v=circle(*parameters[4:6])
    co,si=[ONE],[ZERO]
    for j in range(max(abs(m) for _,m,_ in modes)):
        co.append(co[j]*c-si[j]*s)
        si.append(si[j]*c+co[j]*s)
    # left unit vector (a,b), right unit vector (u,v)
    return [(a if k=="R" else b)*(u if j==1 else v)*(co[m] if m>=0 else si[-m]) for k,m,j in modes]


def inv2(A,b):
    (p,q),(s,t)=A
    det=p*t-q*s
    require(det!=0,"singular m=0 calibration")
    return [(b[0]*t-b[1]*q)/det, (p*b[1]-s*b[0])/det]


def matched(C,modes,free_x,d):
    i,j=modes.index(("R",0,1)),modes.index(("Z",0,-1))
    x=list(free_x)
    x[i]=x[j]=ZERO
    x[i],x[j]=inv2([[r[i],r[j]] for r in C],[q-dot(r,x) for q,r in zip(d,C,strict=True)])
    require([dot(r,x) for r in C]==list(d),"wrong axis")
    return x,i,j


def quadratic(data,x,rs):
    """Return an exact squared norm and its half-gradient in coefficient coordinates."""
    ms=data['ms']
    require(ms==list(range(-8,9)),"bad poloidal labels")
    radius=[round(Q(v)*100) for v in data['rhos']]
    require(len(set(radius))==len(radius) and all(abs(Q(r,100)-v)<Q(1,10**12)
            for r,v in zip(radius,data['rhos'],strict=True)),"inexact or duplicate radial labels")
    scale=2*(rs[-1]**2-rs[0]**2)
    sqnorm=ZERO
    out=[ZERO]*len(x)
    for j,r in enumerate(rs):
        w=Q(rs[min(j+1,len(rs)-1)]**2-rs[max(0,j-1)]**2,scale)
        for m,row in zip(ms,data['B1'][radius.index(r)],strict=True):
            v=dot(row,x)
            u=w*v/(4 if m else 2)
            sqnorm+=u*v
            out=[a+u*c for a,c in zip(out,row,strict=True)]
    require(dot(out,x)==sqnorm,"quadratic mismatch")
    return sqnorm,out


def check(models, cert, tolerance=Q(1,10000)):
    """A posteriori sandwich for one model or a common non-translation control with recourse."""
    cap,outer=Q(cert["cap"]),cert['outer']
    require(cap>0 and (outer is None or outer>0),"bad budgets")
    modes=labels(cert["modes"])
    d=cert['d']
    xbase=cert['x']
    total=[ZERO]*len(xbase)
    intercept=penalty=kappa=upper=weight_sum=ZERO
    records=[]
    for z,part in zip(models,cert["terms"],strict=True):
        require(labels(z["modes"])==modes,"boundary mismatch")
        x,i,j=matched(z["axis"],modes,xbase,d)
        blocks=continuous(x,modes,cap)
        ys,y=quadratic(z,x,CORE100)
        gs,g=quadratic(z,x,OUTER100)
        require(outer is None or gs<=outer*outer,"shell cap exceeded")
        a,eta=part['alpha'],part['eta']
        require(a>=0 and eta>=0 and (outer is not None or eta==0),"invalid weights")
        weight_sum+=a
        ny,ng=up_sqrt(ys),up_sqrt(gs)
        upper=max(upper,ny)
        if eta: penalty+=outer*eta
        c=[(a*u/ny if ny else ZERO)+(eta*v/ng if ng else ZERO)
           for u,v in zip(y,g,strict=True)]
        for mass,theta in part["atoms"]:
            require(mass>=0,"negative supporting weight")
            kappa+=mass
            c=add(c,times(mass,atom(modes,theta)))
        C=z["axis"]
        mu=inv2([[r[k] for r in C] for k in (i,j)],[c[i],c[j]])
        intercept+=dot(mu,d)
        reduced=add(c,times(-mu[0],C[0]),times(-mu[1],C[1]))
        require(reduced[i]==reduced[j]==0,"nonzero calibration residual")
        total=add(total,reduced)
        records.append(dict(source=part["source"], peak_proof=blocks,
                            core_hi=outward(ny,True),outer_hi=outward(ng,True),
                            mu_norm_hi=outward(up_sqrt(dot(mu,mu)),True),
                            calibration=[outward(x[k],True,16) for k in (i,j)]))
    require(weight_sum==1 and len(records)>0,"bad epigraph weights")
    residual=up_sqrt(dot(total,total))
    cost=kappa+2*residual
    lower=intercept-penalty-cap*cost
    require(lower<=upper,"inconsistent bounds")
    require(upper-lower<tolerance*upper,"relative gap exceeds bound")
    return dict(lower=outward(lower,False),upper=outward(upper,True),
                relative_gap_hi=outward((upper-lower)/upper,True),
                intercept_lo=outward(intercept,False),shape_price_hi=outward(cost,True),
                shell_price_hi=outward(sum(p['eta'] for p in cert["terms"]),True),
                stationarity_hi=outward(residual,True,16),models=records)
