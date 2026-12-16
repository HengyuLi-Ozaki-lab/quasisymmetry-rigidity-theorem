"""AZ. Compute certified lower bounds without truncating the measured function.

All physical quantities are nondimensional. r^2 is toroidal flux divided by
pi B_axis R_axis^2. The output is a double-angle RMS with normalized 2r dr.
Bounds concern a prescribed sector of the field including its axisymmetric
background's moving-axis response. Coefficients and residuals use the rows
in witness/algebra.json, not a rescaled chart. No fitted error parameters.
"""
from math import factorial
from itertools import permutations
import sys
import argparse
import json
from rigorous import Q,ZERO,ONE,outward,require,up_sqrt
from paths import HERE,OUT,read,write,sha
from witness.poles import enclosure,det,Interval as I

SOURCE=HERE/"witness/algebra.json"
LOCK_NOTE="7fa0b7eba26c8bfe9d1303c8823caa9b6e55c9ddd02224cb3700290d82a179f9"  # historical metadata only, FORECAST_2026-12-16_AZ
FILE=OUT/"tube.json"
IDX=[(0,0),(1,1),(1,-1),(2,0),(2,2),(2,-2),(3,1),(3,-1),(3,3),(3,-3)]
DIG=38
UNIT=Q(1,10**DIG)


def lower_sqrt(x):
    require(x>=0,"radical")
    return max(ZERO,up_sqrt(x,DIG)-UNIT)


def box(z):
    """Trim large rational denominators outwards for interval operations."""
    return I(Q(outward(z.a,False,DIG)),Q(outward(z.b,True,DIG)))


def divide(x,y):
    require(y.sign()!=0,"interval zero")
    return box(x*I(1/y.b,1/y.a))


def size(x):return max(abs(x.a),abs(x.b))


def rank_zero(src,columns):
    """A determinant vanishes identically modulo e^4-e4. No irreducibility needed."""
    e=Q(src["e4"])
    ans=[ZERO]*4
    for perm in permutations(range(3)):
        neg=sum(perm[j]>perm[i] for i in range(3) for j in range(i))%2
        v=[Q((-1)**neg),ZERO,ZERO,ZERO]
        for i,j in enumerate(perm):
            new=[ZERO]*4
            a=list(map(Q,src["rows"][i][columns[j]]))
            require(len(a)==4,"degree")
            for s,x in enumerate(v):
                for t,y in enumerate(a):new[(s+t)%4]+=x*y*(e if s+t>=4 else 1)
            v=new
        ans=[x+y for x,y in zip(ans,v,strict=True)]
    return not any(ans)


def dot(x,y):return sum((a*b for a,b in zip(x,y,strict=True)),I(0))


def eigen(M):
    """Interval for the smaller eigenvalue of a real 2x2 symmetric matrix."""
    a,b,c=M[0][0],M[0][1],M[1][1]
    v=(a-c)*(a-c)+4*b*b
    require(v.b>=0,"eigenvalue interval")
    root=I(lower_sqrt(max(v.a,ZERO)),up_sqrt(v.b,DIG))
    return box((a+c-root)*Q(1,2))


def rows(name):
    src=read(SOURCE)[name]
    Z=[[box(v) for v in row] for row in enclosure(src)]
    for i in (8,9):require(rank_zero(src,(6,7,i)),"extra cubic constraint")
    # w annihilates the cubic block; normalize it to w^T H_(B20) = 1.
    a,b,t=[list(col) for col in zip(*Z)][6:8]+[[r[3] for r in Z]]
    cross=[a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3)]
    denominator=dot(cross,t)
    require(denominator.sign()!=0,"choose a new chart")
    w=[divide(x,denominator) for x in cross]
    short=[]
    for j,col in enumerate(zip(*Z)):
        s=box(dot(w,col))
        if 6<=j<=9:
            require(s.sign()==0,"cross product invalid")
            s=I(0)
        short.append(s)
    require(any(x.sign() for x in short[10:]),"no forced quadratic component")
    D=[r[10:] for r in Z]
    e=eigen([[dot(a,b) for b in zip(*D)] for a in zip(*D)])
    require(e.a>0,"no uniform cubic rank")
    return Z,w,short,lower_sqrt(e.a)


def inverse_entry(m,a,b,d):
    """Inverse Cauchy matrix for t^m on [0,1], powers 0 through d."""
    require(min(m,a,b)>=0 and max(a,b)<=d,"power index")
    def factor(i):
        return factorial(m+1+i+d)//(factorial(m+i)*factorial(i)*factorial(d-i))
    v=Q((-1)**(a+b)*factor(a)*factor(b),m+1+a+b)
    require(v.denominator==1,"Cauchy denominator")
    return v


def gram_inv(p,r):
    """Only ten extraction rows matter, including the price of all free higher terms."""
    require(p>=4 and 0<r<=1,"degree/radius")
    out=[]
    for j,m in IDX:
        k=abs(m)
        w=4 if k else 2
        d=(p-1-k)//2
        out.append([w*inverse_entry(k,(j-k)//2,(i-k)//2,d)/r**(j+i) if m==n else ZERO for i,n in IDX])
    return out


def minimizer_gram(Z,J):
    """D^T (H J H^T)^(-1) D for the relaxed polynomial optimum."""
    H=[r[:10] for r in Z];D=[r[10:] for r in Z]
    S=[[dot([dot(a,c) for c in J],b) for a in H] for b in H]
    d=det(S)
    require(d.a>0,"indeterminate row rank")
    def adj(i,j):
        p,q=[l for l in range(3) if l!=j]
        u,v=[l for l in range(3) if l!=i]
        return divide((S[p][u]*S[q][v]-S[p][v]*S[q][u])*(-1)**(i+j),d)
    T=[[adj(i,j) for j in range(3)] for i in range(3)]
    L=[[box(dot([dot(a,row) for row in T],b)) for a in zip(*D)] for b in zip(*D)]
    C=eigen(L)
    require(C.a>0,"precision exhausted")
    return C,L,T


def tensor(A,J,k,R):
    """Upper bound for r^k sqrt(tr(A J(r) A^T)), uniform for 0<r<=R."""
    value=ZERO
    for row in A:
        require(all(not size(row[i]) or j<=k for i,(j,m) in enumerate(IDX)),"nonzero higher row")
        for i,(a,_) in enumerate(IDX):
            for j,(b,_) in enumerate(IDX):
                value+=size(row[i])*size(row[j])*abs(J[i][j])*R**(2*k)
    return up_sqrt(value,DIG)


def constants(data,p,R):
    Z,w,s,sigma=data
    J=gram_inv(p,R)
    A2=tensor([s],J,2,R)
    A3=tensor(Z,J,3,R)
    return A2,A3,up_sqrt(sum(size(a)**2 for a in w),DIG),sigma


def support(data,axis,chi,p,R):
    Z,w,s,sigma=data
    b2,b3,W,_=constants(data,p,R)
    dmin=lower_sqrt(sum(x*x for x in axis))
    c=dot(s[10:],axis)
    cross=max(c.a,-c.b,ZERO)
    return (max(ZERO,cross-W*chi)/b2,max(ZERO,sigma*dmin-chi)/b3)


def positive_root(t,n):
    """Find an underestimate for t^(1/n) in [0,1]."""
    require(t>=0 and n>=1,"root")
    if t>=1:return ONE
    a,b=0,10**30
    objective=t.numerator*b**n
    while a+1<b:
        c=(a+b)//2
        if c**n*t.denominator<=objective:a=c
        else:b=c
    return Q(a,10**30)


def power_bound(C,k,R,p,rem):
    """Optimize the lower bound over the inner radius, then substitute a rational point."""
    require(k in (2,3) and p>k and rem>=0 and C>=0,"power bound")
    tail=rem/lower_sqrt(Q(p+1))
    t=min(R,positive_root(Q(k+1,p+1)*C/tail,p-k)) if tail else R
    return max(ZERO,t/R*(C*t**k-tail*t**p)),t


def fixed(data,axis,chi,p,R):
    _,K,T=minimizer_gram(data[0],gram_inv(p,R))
    a=dot(axis,[dot(row,axis) for row in K])
    return max(ZERO,lower_sqrt(max(a.a,ZERO))-chi*up_sqrt(sum(T[i][i].b for i in range(3)),DIG))


def query(data,axis,chi,R,p,rem,analytic=None):
    require(len(axis)==2 and min(chi,rem)>=0 and type(p) is int and p>=4 and 0<R<=1,"invalid data")
    if analytic is not None:
        require(R<analytic,"analytic radius must exceed observation radius")
        # If ||f_j||_ang <= M / L^j, the tail is bounded by rem_eff * r^p.
        rem=rem/analytic**p/(1-R/analytic)
    C=support(data,axis,chi,p,R)
    b=[power_bound(c,k,R,p,rem) for c,k in zip(C,(2,3),strict=True)]
    B=max(ZERO,fixed(data,axis,chi,p,R)-rem*R**p/lower_sqrt(Q(p+1)))
    def rec(t):
        return dict(RMS_lo=outward(t[0],False,24),test_radius=str(t[1]))
    value=max(B,b[0][0],b[1][0])
    return dict(p=p,analytic_radius=str(analytic) if analytic else None,R=str(R),axis=list(map(str,axis)),
            jet_residual_bound=str(chi),remainder_coefficient=str(rem),
            whole=rec((B,R)),from_2=rec(b[0]),from_3=rec(b[1]),RMS_lo=outward(value,False,24))


def archive(save=False):
    keys=list(read(SOURCE))
    summary={}
    R=Q(1,10)
    def limits(v):
        return [outward(v.a,False,16),outward(v.b,True,16)]
    for name in keys:
        data=rows(name)
        Z,w,s,sigma=data
        info=dict(axis_sigma_lo=outward(sigma,False,14),b2=[limits(-a) for a in s[10:]],
                  chart_normalization="w^T H_20 = 1",ranks=[2,3,2,3],results={})
        for p in (4,5,6,8,12,20,32):
            v,L,T=minimizer_gram(Z,gram_inv(p,R))
            a,b,m,_=constants(data,p,R)
            c=I(lower_sqrt(v.a),up_sqrt(v.b,DIG))
            info["results"][str(p)]=dict(polynomial_min=limits(c),M2_hi=outward(a,True,14),
                    M3_hi=outward(b,True,14),w_norm_hi=outward(m,True,14),
                    all_directions_c3_lo=outward(sigma/b,False,14))
        summary[name]=info
        print(name,"b2",[a[0] for a in info["b2"]],"polynomial minimum",
              [(p,x["polynomial_min"][0]) for p,x in info["results"].items()],flush=True)
    obj=dict(source=sha(SOURCE),record=LOCK_NOTE,R=str(R),cases=summary)
    if save:
        require(not FILE.exists(),"existing AZ")
        write(FILE,obj)
    else:require(read(FILE)==obj,"constant archive")
    return obj


if __name__=="__main__":
    if not __debug__:raise RuntimeError("no -O")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--save",action="store_true")
    p.add_argument("--case",choices=list(read(SOURCE)))
    p.add_argument("--axis",nargs=2,metavar=("radial","vertical"))
    p.add_argument("--chi")
    p.add_argument("--p",type=int)
    p.add_argument("--R")
    p.add_argument("--M")
    p.add_argument("--analytic")
    # argparse mistakes negatives in -a/b or -1e-4 notation for flags.
    args=[" "+t if len(t)>1 and t[0]=="-" and t[1] in ".0123456789" else t for t in sys.argv[1:]]
    a=p.parse_args(args)
    if a.case:
        if a.save or any(x is None for x in [a.axis,a.chi,a.p,a.R,a.M]):
            p.error("a query requires --case --axis dR dZ --chi e --p p --R R --M M")
        print(json.dumps(query(rows(a.case),list(map(Q,a.axis)),Q(a.chi),Q(a.R),a.p,Q(a.M),
                           Q(a.analytic) if a.analytic is not None else None),indent=2))
    else:
        if any(x is not None for x in [a.axis,a.chi,a.p,a.R,a.M,a.analytic]):p.error("missing --case")
        archive(a.save)
