"""Generate one additional candidate on a ray. This optimizer proves no bound.

All inputs are the archived linear responses. The acceptance routine in
reach.py verifies each pair of primal and dual vectors in rational arithmetic.
"""
import math
from dataclasses import dataclass
import numpy as np
from numpy.linalg import norm, solve
from scipy.optimize import minimize, minimize_scalar, nnls
from paths import read, DATA, OUT, sha
from field import CORE, SHELL, weighted_matrix


@dataclass
class Response:
    C: np.ndarray       # m/m
    Y: np.ndarray       # core T/m
    G: np.ndarray       # outer T/m
    modes: list
    d: np.ndarray
    source: str

    @classmethod
    def load(cls, source, direction):
        if source.startswith("desc"):
            path = DATA / f"e4_response_n3_M{int(source[4:])}.json"
        else:
            path = OUT / f"{source}.json"
        v = read(path)
        d = np.array(direction, float)
        Y, G = [weighted_matrix(v["B1"], v["rhos"], v["ms"], rs) for rs in (CORE, SHELL)]
        C = np.array(v["axis"])
        if C.shape != (2, Y.shape[1]) or len(v["modes"])!=C.shape[1] or d.shape != (2,):
            raise ValueError("Shape mismatch")
        if not all(np.isfinite(z).all() for z in (C,Y,G,d)) or np.linalg.matrix_rank(C)<2:
            raise ValueError("Invalid or deficient axis map")
        return cls(C, Y, G, [tuple(m) for m in v["modes"]], d, sha(path))

    @property
    def translations(self):
        return [self.modes.index(q) for q in (("R",0,1),("Z",0,-1))]

    def match(self, x=None):
        y = np.zeros(len(self.modes)) if x is None else np.array(x, float)
        y[self.translations] += solve(self.C[:, self.translations], self.d - self.C @ y)
        return y


def basis(theta, modes):
    """Two 2-vectors for the spectral norm of [[a,b],[c,d]] at each boundary theta."""
    theta = np.atleast_1d(theta)
    mat = np.zeros((theta.size,4,len(modes)))
    for i, (kind,m,k) in enumerate(modes):
        if kind not in ("R","Z") or k != (1 if (kind=="R") == (m>=0) else -1):
            raise ValueError(f"Unexpected label {kind,m,k}")
        j = (0 if kind=="R" else 2)+(k<0)
        mat[:,j,i] = np.sin(abs(m)*theta) if m<0 else np.cos(m*theta)
    a,b,c,d = np.moveaxis(mat, 1, 0)
    return np.stack([a+d,c-b,a-d,c+b], axis=1)


def scores(matrix, x, jac=False):
    s = (matrix@x).reshape(-1,2,2)
    n = norm(s,axis=2)
    if jac:
        u = np.divide(s, n[:,:,None], out=np.zeros_like(s), where=(n[:,:,None]>1e-16))
        return np.einsum('ij,ijk->ik',u.reshape(-1,4),matrix)/2
    return n.sum(axis=1)/2


def maxima(x, modes, n=1024):
    """Candidate maxima, descending. An even function, search [0,pi]."""
    theta = np.linspace(0.,np.pi,n+1)
    v = scores(basis(theta,modes), x)
    if np.ptp(v) < 1e-13:
        return [(float(v.max()),float(theta[v.argmax()]))]
    ids = np.flatnonzero((v[1:-1]>=v[:-2]) & (v[1:-1]>v[2:])) + 1
    out = [(float(v[i]),float(theta[i])) for i in (0,n)]
    for i in ids:
        f = lambda z: -scores(basis([z],modes), x)[0]
        z = minimize_scalar(f, bounds=(theta[i-1],theta[i+1]), method='bounded',
                            options={'xatol':1e-14})
        out.append((-float(z.fun),float(z.x)))
    return sorted(out, reverse=True)


def half(z):
    return [round(math.cos(z*.5)*10**15),round(math.sin(z*.5)*10**15)]


def params(x, modes, theta):
    a,b,c,d=basis(theta,modes)[0] @ x
    minus,plus=math.atan2(b,a),math.atan2(d,c)
    return half(theta)+half((minus+plus)/2)+half((plus-minus)/2)


def recourse(R):
    n=R.C.shape[1]
    T=np.delete(np.eye(n),R.translations,axis=1)
    T[R.translations]=-np.linalg.solve(R.C[:,R.translations],R.C@T)
    return R.match(), T


T=.060
S=.950
B=2.90


def suggest(names,direction,reserve=2.e-6,debug=False,limits=(T,S,B)):
    T,S,B=limits
    d=np.asarray(direction,float)
    if d.shape!=(2,) or not norm(d)>0: raise ValueError("need a nonzero direction")
    d=d/norm(d)
    rr=[Response.load(k,direction=d) for k in names]
    V=[np.column_stack(recourse(r)) for r in rr]
    # Whiten the objective and all constraints together.
    W=np.vstack([np.vstack((r.Y@p/T,r.G@p/S,p/B)) for r,p in zip(rr,V,strict=True)])/np.sqrt(len(rr))
    _,s,E=np.linalg.svd(W,full_matrices=False)
    K=E.T/s
    cost=-K[0]/norm(K[0])
    A=[(p@K,r.Y@p@K/T,r.G@p@K/S) for p,r in zip(V,rr,strict=True)]
    angles=[np.linspace(0,np.pi,25) for _ in rr]
    u=np.zeros(25)
    for it in range(40):
        F=[basis(a,r.modes) for a,r in zip(angles,rr,strict=True)]
        def fun(u):
            z=[]
            for (P,Y,G),theta in zip(A,F,strict=True):
                c,g=Y@u,G@u
                z.extend([(1-reserve)**2-c@c,(1-reserve)**2-g@g])
                z.extend(1-reserve-scores(theta,P@u)/B)
            return np.array(z)
        def grad(u):
            out=[]
            for (P,Y,G),theta in zip(A,F,strict=True):
                out.extend([-2*(Y.T@(Y@u)),-2*(G.T@(G@u))])
                out.extend(-scores(theta,P@u,True)@P/B)
            return np.array(out)
        res=minimize(lambda v:cost@v,u,jac=lambda _:cost,method="SLSQP",
              constraints=dict(type="ineq",fun=fun,jac=grad),options=dict(ftol=1e-11,maxiter=400))
        u=res.x
        if not np.isfinite(u).all() or fun(u).min()<-2e-7:
            raise ArithmeticError((res.message,fun(u).min()))
        added=0
        candidates=[]
        for j,((P,Y,G),r) in enumerate(zip(A,rr,strict=True)):
            tops=maxima(P@u,r.modes,n=512)
            candidates.append([a for peak,a in tops if peak/B>1-reserve-3e-7])
            new=[a for peak,a in tops if peak/B>1-reserve+5e-10 and min(abs(angles[j]-a))>1.e-11]
            added+=len(new)
            angles[j]=np.unique(np.r_[angles[j],new])
        if debug:print(it,res.message,res.nit,round(10*(K@u)[0],10),added)
        if not added:break
    else:raise ArithmeticError("peak exchange limit")
    tags=[];normal=[]
    for i,((P,Y,G),r) in enumerate(zip(A,rr,strict=True)):
        for kind,M,scale in (("alpha",Y,T),("eta",G,S)):
            z=M@u
            if norm(z)>=1-reserve-5e-7:
                normal.append(M.T@(z/norm(z)))
                tags.append((i,kind,scale,None))
        values=np.unique(np.r_[angles[i],candidates[i]])
        F=basis(values,r.modes)
        active=scores(F,P@u)/B>1-reserve-5e-7
        for a,c in zip(values[active],scores(F[active],P@u,True),strict=True):
            normal.append(c@P/B)
            tags.append((i,"atoms",B,params(P@u,r.modes,a)))
    mass,err=nnls(np.array(normal).T,-cost,maxiter=10000)
    tests=[dict(alpha=0,eta=0,atoms=[]) for _ in rr]
    for value,(i,k,scale,h) in zip(mass,tags,strict=True):
        if value==0:continue
        if k=="atoms":tests[i]["atoms"].append([float(value/scale),h])
        else:tests[i][k]=float(value/scale)
    x=K@u
    return dict(d=(x[0]*d).tolist(),y=x[1:].tolist(),dual=tests,status=str(res.message),rounds=it+1,
                residual=float(err),reserve=reserve)
