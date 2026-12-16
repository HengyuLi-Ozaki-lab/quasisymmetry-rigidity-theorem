"""Independent verification for BF and BG.

Build weighted Chebyshev coefficient vectors by forward recurrence. A thin
orthonormal basis yields nodal values, then the two remaining axis directions.
No rational kernel, original inverse routine, or analytic_price imports.
Read the archived answers only after solving the comparison problems.
"""
import argparse
from pathlib import Path
from fractions import Fraction as Q
from math import ceil,log
import json
import numpy as np
import gmpy2 as gp

HERE=Path(__file__).resolve().parent
OUT=HERE/"results"
gp.get_context().precision=292
Z=gp.mpfr(0)
O=gp.mpfr(1)


def num(x):
    if isinstance(x,str) and "/" in x:return num(Q(x))
    if isinstance(x,Q):return gp.mpfr(x.numerator)/x.denominator
    return gp.mpfr(x)


def data(path):
    return json.loads(path.read_text(),parse_float=gp.mpfr)


def matrix(x):return np.asarray(x,dtype=object)
def full(shape):return np.full(shape,Z,dtype=object)
def eye(n):
    x=full((n,n));np.fill_diagonal(x,O);return x


def cholesky(a):
    n=len(a)
    L=full(a.shape)
    for i in range(n):
        for j in range(i+1):
            v=a[i,j]-sum(L[i,:j]*L[j,:j],Z)
            if i==j:
                assert v>0
                L[i,j]=gp.sqrt(v)
            else:L[i,j]=v/L[j,j]
    return L


def lower(L,v):
    b=v.copy()
    for j in range(len(v)):b[j]=(b[j]-L[j,:j]@b[:j])/L[j,j]
    return b


def solve(a,b):
    L=cholesky(a)
    x=lower(L,b)
    for j in reversed(range(len(x))):x[j]=(x[j]-L[j+1:,j]@x[j+1:])/L[j,j]
    return x


def mag(x):return gp.sqrt(sum((v*v for v in x.flatten()),Z))


H=matrix([[num(t) for t in v] for v in data(HERE/"witness/primitive.json")["ITER01-3"]["H"]])
ref=data(HERE/"data/normalization.json")
B0=ref["B_ax"];R0=ref["R_ax"]
rs=[num(k)/100 for k in range(8,31,2)]
rmax=num("0.4086168654581454")*rs[-1]
t=matrix([(u/rs[-1])**2 for u in rs])
q0=(rs[-1]+rs[0])/(rs[-1]-rs[0])
z0=-(1+t[0])/(1-t[0])
z=(2*t-1-t[0])/(1-t[0])
channels=[0,1,-1,2,-2,3,-3]
dof=[(0,3),(1,6),(2,7),(4,),(5,),(8,),(9,)]
w=matrix([gp.sqrt(O/2)]+[O/2]*6)
factor=matrix([[w[i]*(rs[-1]/u)**abs(k) for u in rs] for i,k in enumerate(channels)])


def load_inputs():
    result={}
    wheres={"P":"blind801/shaped","AU":"check801/shaped","rigid":"blind801/rigid","small_x10":"small801/shaped"}
    for key,folder in wheres.items():
        f=data(OUT/folder/"summary.json")
        a=10 if key=="small_x10" else 1
        d=matrix([x*a/R0 for x in f["final"]["axis_m"]])
        values=matrix([[a*f["B1_T"][f["rhos"].index(r)][f["ms"].index(k)]/B0 for r in rs] for k in channels])
        result[key]=d,factor*values
    result["target"]=matrix([v/R0/100 for v in data(OUT/"fixed7.proof.json")["d"]]),full((7,len(t)))
    return result


def polynomials(lam,only_nodes=False):
    lam=num(lam)
    x=z if only_nodes else np.r_[z,z0,Z]
    nsteps=ceil(92/log(float(lam/(1 if only_nodes else q0))))+12
    a=full((len(x),nsteps))
    a[:,0]=O
    a[:,1]=x/lam
    if not only_nodes:
        a[-1,0]=Z
        a[-1,1]=2/(1-t[0])/lam
    for j in range(2,nsteps):
        a[:,j]=2*x*a[:,j-1]/lam-a[:,j-2]/lam**2
        if not only_nodes:
            a[-1,j]=(2*z0*a[-1,j-1]+4*a[-2,j-1]/(1-t[0]))/lam-a[-1,j-2]/lam**2
    return a


def projected(L):
    mats=[]
    for i,(m,idx) in enumerate(zip(channels,dof)):
        a=full((3,L.shape[1]))
        for u,j in enumerate(idx):
            a+=np.outer(H[:,j]/w[i]/rmax**(2*u+abs(m)),L[-2+u])
        mats.append(a)
    return np.hstack(mats)


def minnorm(C,rhs):
    u=solve(C@C.T,rhs)
    x=C.T@u
    assert mag(C@x-rhs)<num('1e-51')
    return x,u


def pair(lam,items,save_demo=False):
    a=polynomials(lam)
    L=cholesky(a@a.T)
    n=len(t)
    C=projected(L)
    B=np.hstack([M[:,n:] for M in np.hsplit(C,7)])
    out={}
    for key,(d,v) in items.items():
        rhs=-H[:,10:]@d
        x0,_=minnorm(C,rhs)
        free,alpha=minnorm(B,rhs)
        fix=np.hstack([np.r_[lower(L[:n,:n],u),Z,Z] for u in v])
        y,res=minnorm(B,rhs-C@fix)
        cost=gp.sqrt(mag(fix)**2+mag(y)**2)
        out[key]=matrix([mag(x0),mag(free),cost,mag(fix),mag(y)])
    if save_demo:return out,L,C
    return out


def demo(L,C,d,tau):
    n=len(t)
    diag=(np.r_[t[1:],t[-1]]-np.r_[t[0],t[:-1]])/(2*(1-t[0]))
    X=[];pw=[]
    for k,G in zip(channels,np.hsplit(C,7)):
        U=np.diag([gp.sqrt(a*b**abs(k)) for a,b in zip(diag,t)])@L[:n]
        V=eye(len(L))+U.T@U/tau
        X.append(solve(V,G.T))
        pw.append(U)
    T=np.vstack(X)
    f=T@solve(C@T,-H[:,10:]@d)
    samples=np.hstack([u@v for u,v in zip(pw,np.split(f,7))])
    return mag(f),mag(samples)


def tail(lam,d,y):
    # Annihilator of degrees 0:11, recovered by triangularizing those rows.
    a=polynomials(lam)
    n=len(t)
    G=a[:n,:n]
    U=solve(G@G.T,G@a[n:,:n].T).T
    P=a[n:]-U@a[:n]
    assert mag(P[:,:n])<num("1e-65")
    rows=projected(P)
    h=-H[:,10:]@d-projected(U)@y.flatten()
    cost=mag(minnorm(rows,h)[0])
    # Minimize exactly inside degrees 0:12 by orthogonalizing the 12 samples.
    aa=a[:,:n+1]
    K=aa[:n]
    axis=aa[n:]-aa[n:]@K.T@solve(K@K.T,K)
    rhs=-H[:,10:]@d
    upper=mag(minnorm(projected(axis),rhs)[0])
    return cost,upper


def verify():
    items=load_inputs()
    results={}
    for key in ["5/2","4","8"]:
        z,L,C=pair(num(key),items,True)
        for a,v in z.items():results[a+"_"+key]=v
        if key=="4":demo_L=L;demo_C=C
    d,Y=items["P"]
    # Independently construct the exact list of rational breakpoints.
    points=sorted(set([Q(a*2**k,64) for k in (1,2,3) for a in range(64,129)]))
    v=polynomials(q0,True)
    L=cholesky(v@v.T)
    val=mag(lower(L,Y.T))
    left=Q(19,11)
    bounds=[]
    for i,f in enumerate(points):
        if i%32==0:print("series",f,flush=True)
        pairval=pair(f,{"P":(d,Y)})["P"]
        _,hidden,fit,*_=pairval
        bounds.append((left,f,val,hidden))
        left,val=f,fit
    bounds.append((left,None,*tail(O*16,d,Y)))
    record=data(OUT/"annulus/kernel.json")
    cover=data(OUT/"annulus/continuum.json")["proof"]["P"]
    assert set(results)==set(record["prices"])
    worst=Z
    for key,row in results.items():
        table=record["prices"][key]
        for t,v in zip(["axis_only","invisible","fit","samples_only","extra_axis"],row):
            a,b=map(num,table[t])
            e=max(Z,a-v,v-b)
            worst=max(worst,e)
            assert e<num("1e-29"),(key,t,v,a,b)
    print("kernel, 15 cases x 5 quantities, max interval miss",float(worst))
    trial=record["demo"]
    a,b=demo(demo_L,demo_C,items["target"][0],num(trial["tau"]))
    assert a<=num(trial["M"]) and num(trial["RMS"][0])<=b<=num(trial["RMS"][1])
    print("synthetic target norm and RMS",float(a),float(b))
    lo=O*10000
    for (i,j,a,b),row in zip(bounds,cover["cover"],strict=True):
        assert i==Q(row["left"]) and ((j is None and row["right"]=="infinity") or j==Q(row["right"]))
        for x,y in [(a,num(row["fit_lo"])),(b,num(row["hide_hi"]))]:
            assert abs(x-y)<num("1e-18")*max(1,x),str((i,j,x,y))
        assert a/b+num("1e-24")>=num(row["ratio_lo"])
        lo=min(lo,a/b)
    print("all",len(bounds),"intervals, minimum",float(lo),"unbounded tail",float(bounds[-1][2]/bounds[-1][3]))
    print("PASS independent direct Chebyshev series, orthogonal rows and polynomial invisibility")


if __name__=="__main__":
    if not __debug__:raise RuntimeError("use Python without -O")
    verify()
