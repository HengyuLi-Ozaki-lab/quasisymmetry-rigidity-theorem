"""BE. Explicit candidate checks for the positive-annulus rate theorem.

The proof is in the paper, Sections 5 to 7. Floating diagnostics exercise the high-degree
normalizations, the first derivative, all axis directions and common roots.
No numerical interpolation of an experimental field is used.
"""
import argparse
import math
import numpy as np
from numpy.polynomial import Legendre,Chebyshev
from scipy.special import roots_legendre
from paths import HERE,OUT,read,sha,write

FILE=OUT/"annulus"/"rates.json"
LOCK_NOTE="3a7ac4c4215a4019600b65178681f4dd3ffc058dcc515580076fe410af8c890f"  # historical metadata only, FORECAST_2026-12-16_BE
SOURCE=HERE/"witness/primitive.json"


def evaluate(q,lam,N,a,x0,beta,B,H,which):
    u=Legendre.basis(N) if which=="Gauss" else Chebyshev.basis(N)
    p=u/u(x0)
    v=p.deriv()(x0)*beta
    # A single polynomial multiplying the m=0,1c,1s channels.
    T=H[:,[0,1,2]]*np.array([1,1/B,1/B])+H[:,[3,6,7]]*np.array([B**-2,B**-3,B**-3])*v
    c=np.linalg.solve(T,-H[:,10:])
    assert np.linalg.norm(T@c+H[:,10:])<2e-12
    mu=p.convert(kind=Chebyshev).coef if which=="Gauss" else p.coef
    analytic=np.linalg.norm(mu*lam**np.arange(len(mu)))
    angles=np.sqrt([.5,.25,.25]).reshape(-1,1)
    # N+1 nodes integrate both the scalar square and the m=1 disk factor.
    t,w=roots_legendre(N+1)
    k=(1+t)*(1-a)/2+a
    y=w*p(t)**2/2
    rms=np.sqrt([y.sum(),k@y,k@y])
    # Analytical norm of a polynomial on the full observation window.
    def sv(R):
        return np.sort(np.linalg.svd(angles*R[:,None]*c,compute_uv=False))
    s1=sv(rms)
    s2=sv(np.ones(3)*analytic)
    roots=roots_legendre(N)[0] if which=="Gauss" else np.cos((np.arange(N)+.5)*np.pi/N)
    residue=np.max(abs(p(roots)))*q**N
    assert residue<1e-9
    return dict(N=N,basis=which,derivative_over_N=v/N,continuous_times_NqN=(s1*N*q**N).tolist(),
           analytic_times_Nq_over_lambda_N=(s2*N*(q/lam)**N).tolist(),nodal_relative_error=residue)


def run(save=False):
    a=(.08/.30)**2
    x0=-(1+a)/(1-a)
    beta=2/(1-a)
    q=abs(x0)+math.sqrt(x0*x0-1)
    assert abs(q-19/11)<1e-14
    B=.30*.4086168654581454
    H=np.array(read(SOURCE)["ITER01-3"]["H"],float)
    records={}
    for lam in (2.5,4.,8.):
        y=[evaluate(q,lam,N,a,x0,beta,B,H,src)
            for N in (4,8,12,16,24,32,48,64) for src in ("Gauss","Chebyshev")]
        omega=1-math.log(q)/math.log(lam)
        for key in ("continuous_times_NqN","analytic_times_Nq_over_lambda_N"):
            v=np.array([z[key] for z in y])
            assert v.min()>0 and np.max(v.max(axis=0)/v.min(axis=0))<6
        records[str(lam)]=dict(omega=omega,power=1/omega,values=y)
        print("lambda",lam,"omega",omega,"price exponent",1/omega,"Gauss N=64",y[-2])
    obj=dict(registration=LOCK_NOTE,input=sha(SOURCE),q=q,records=records)
    if save:
        if FILE.exists():raise FileExistsError(FILE)
        write(FILE,obj)
    else:
        other=read(FILE)
        assert obj["registration"]==other["registration"] and obj["input"]==other["input"]
        for k,v in records.items():
            t=other["records"][k]
            for z,f in zip(v["values"],t["values"],strict=True):
                for name,value in z.items():
                    if isinstance(value,str):assert value==f[name]
                    else:np.testing.assert_allclose(value,f[name],rtol=2e-10,atol=1e-11)


if __name__=="__main__":
    if not __debug__:raise RuntimeError("no -O")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--save",action="store_true")
    run(p.parse_args().save)
