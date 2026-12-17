"""BB, route B. Exact Cartesian equations, flux disk inversion, all observable images.

No imports from the primitive Boozer generator or its supporting modules. Use
the independent strain/transport equations in witness/cylindrical.py. All
angular functions here are finite Laurent series over Q(i)[e]/(e^4-a/h).
The archived rows enter only for the final annihilation test.
"""
from pathlib import Path
import json
import sympy as s
from sympy.polys.agca.extensions import FiniteExtension
from witness.cylindrical import cylinder,params,CASES,DATA,mons

ROOT=Path(__file__).resolve().parent


def raw_image(text,n):
    A,variables=cylinder(text,n)
    # Only a pure fourth-degree vertical displacement lies in the hidden kernel.
    assert A.shape==(55,65)
    R,piv=A.to_DM().rref()
    assert len(piv)==55 and sum(i<53 for i in piv)==52
    free=[j for j in range(65) if j not in piv]
    assert len(free)==10 and variables[free[0]]==(2,4,0)
    X=s.zeros(65,10)
    for j,k in enumerate(free):X[k,j]=1
    B=-R.to_Matrix().extract(range(55),free)
    for i,k in enumerate(piv):X[k,:]=B[i,:]
    assert A*X==s.zeros(55,10)
    assert sum(q!=0 for q in X[:,0])==1
    assert variables[-2:]==[(0,0,0),(2,0,0)]
    return X[:,1:],variables


def fields(text):
    h,a,C,D,E,F,G,l,q,q1=params(text)
    t=s.symbols("eta")
    mod=s.Poly(t**4-a/h,t,domain=s.QQ_I)
    assert mod.is_irreducible
    K=FiniteExtension(mod)
    e=K.generator
    J=K.convert(s.I)
    def asK(x):return x if isinstance(x,type(e)) else K.convert(x)
    class Series:
        """Complex Laurent modes in the clockwise poloidal angle."""
        def __init__(self,z):
            self.c={i:asK(u) for i,u in z.items() if u} if type(z) is dict else ({0:asK(z)} if z else {})
        def __getitem__(self,i):return self.c.get(i,K.zero)
        def __add__(self,z):
            if not isinstance(z,Series):z=Series(z)
            return Series({j:self[j]+z[j] for j in self.c.keys() | z.c.keys()})
        __radd__=__add__
        def __neg__(self):return Series({k:-v for k,v in self.c.items()})
        def __sub__(self,x):return self+(-x)
        def __rsub__(self,x):return -self+x
        def __mul__(self,z):
            if not isinstance(z,Series):return Series({k:v*asK(z) for k,v in self.c.items()})
            y={}
            for i,x in self.c.items():
                for j,v in z.c.items():
                    y[i+j]=y.get(i+j,K.zero)+x*v
            return Series(y)
        __rmul__=__mul__
        def __pow__(self,k):
            out=Series(K.one)
            for _ in range(k):out=out*self
            return out
        def diff(self):
            return Series({i:x*J*i for i,x in self.c.items() if i})
        def integral(self):
            assert not self[0]
            c={i:-J*x/i for i,x in self.c.items()}
            c[0]=-sum(c.values(),K.zero)
            return Series(c)
    o=e**2*h
    X=Series({1:e/2,-1:e/2})
    Y=Series({1:J/(2*e),-1:-J/(2*e)})
    u=-(X**3*C+X*Y**2*D)*o.inverse()
    v=u**2*s.Rational(5,2)-(X**4*E+X**2*Y**2*F+Y**4*G)*o.inverse()
    j1=u*3-X
    j2=v*4+u**2*2-u*X*4+X**2
    # Normalize by toroidal flux. Both angular origins are fixed at the outboard midplane.
    c=-(j2[0]+o*l/2)/4
    bx=X*h
    by=Y*a
    I2=by*X.diff()-bx*Y.diff()
    I3=(by*u+X*Y*(2*D))*X.diff()-(bx*u+X**2*(3*C)+Y**2*D)*Y.diff()
    I3+=by*(X*u).diff()-bx*(Y*u).diff()-X*I2
    V2=(I2-I2[0]).integral()
    V3=(I3-I3[0]-j1*I2[0]).integral()
    T1=j1.integral()
    T2=(j2-j2[0]).integral()+V2*o
    def invert(g):
        return [Series(0),g,g*u-T1*g.diff(),
            g*(v+c)-T1*(g*u).diff()+(j1*T1-T2)*g.diff()-g*T1**2*s.Rational(1,2)]
    x,y=invert(X),invert(Y)
    vphi=[Series(0),Series(0),-V2,-V3+T1*V2.diff()]
    return K,Series,x,y,vphi


def measured(text,n):
    K,S,x,y,vphi=fields(text)
    U,keys=raw_image(text,n)
    h,a,C,D,E,F,G,l,q,q1=params(text)
    def mul(p,z):
        return [sum((p[i]*z[k-i] for i in range(k+1)),S(0)) for k in range(4)]
    def combine(*terms):
        return [sum((u[k]*w for u,w in terms),S(0)) for k in range(4)]
    unit=[S(1),S(0),S(0),S(0)]
    disk={(0,0):unit}
    for i,j in mons(3)[1:]:
        disk[i,j]=mul(x,disk[i-1,j]) if i else mul(y,disk[i,j-1])
    wx=combine((x,h),(disk[2,0],3*C),(disk[0,2],D))
    wy=combine((y,a),(disk[1,1],2*D))
    rad=combine((unit,1),(x,-1),(disk[2,0],1),(disk[3,0],-1))
    field=combine((unit,1),(disk[2,0],l*h/2),(disk[0,2],l*a/2),(disk[3,0],l*C),
            (disk[1,2],l*D),(mul(wx,wx),s.Rational(1,2)),(mul(wy,wy),s.Rational(1,2)))
    # Vphi starts at r^2, so the exponential has only the displayed correction.
    transform=mul(mul(rad,field),combine((unit,1),(vphi,s.I*n)))
    images=[]
    for col in range(U.cols):
        v=combine(*[(disk[i,j],U[k,col]) for k,(f,i,j) in enumerate(keys) if f==4 and U[k,col]])
        vals=mul(transform,v)
        b=[]
        for j,f in enumerate(vals):
            assert all(abs(k)<=j and (j-k)%2==0 for k in f.c)
            for m in range(j%2,j+1,2):
                if m==0:b.append(f[0])
                else:b.extend([f[-m]+f[m],f[-m]-f[m]])
        b.extend([K.convert(U[-2,col]),K.convert(s.I*U[-1,col])])
        images.append(b)
    return K,images


def rank(K,V):
    # Independently check an explicit 9 by 9 minor.
    v=[[r[i] for i in (0,1,2,4,5,8,9,10,11)] for r in V]
    for i in range(9):
        j=next((k for k in range(i,9) if v[k][i]),None)
        if j is None:return i
        v[i],v[j]=v[j],v[i]
        u=v[i][i].inverse()
        v[i]=[a*u for a in v[i]]
        for j in range(i+1,9):
            t=v[j][i]
            if t:v[j]=[b-t*a for a,b in zip(v[i],v[j],strict=True)]
    return 9


def main():
    actual={}
    for name,n in CASES:
        K,V=measured(DATA[name],n)
        assert len(V)==9 and all(len(v)==12 for v in V)
        j=rank(K,V)
        print(name,n,"exact projected rank",j,flush=True)
        assert j==9
        actual[f"{name}-{n}"]=K,V
    archived=json.loads((ROOT/"witness/algebra.json").read_text())
    assert archived.keys()==actual.keys()
    for label,(K,V) in actual.items():
        target=archived[label]
        e=K.generator
        assert e**4==K.convert(s.Rational(target["e4"]))
        def coeff(r):return sum((e**k*s.Rational(a) for k,a in enumerate(r)),K.zero)
        H=[[coeff(r) for r in row] for row in target["rows"]]
        assert len(H)==3 and all(len(z)==12 for z in H)
        for i,row in enumerate(H):
            for l,col in enumerate(V):
                v=sum((x*y for x,y in zip(row,col,strict=True)),K.zero)
                assert not v,(label,i,l,v)
        print(label,"PASS all 27 products exactly zero",flush=True)
    print("PASS two projected spaces agree, provided the archived matrix has rank three")


if __name__=="__main__":
    if not __debug__:raise RuntimeError("no -O")
    main()
