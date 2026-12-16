"""Read the R row from the position recurrence and restrict it to a real orbit.
The input for this computation is the same recurrence used in Section 6.
No table of harmonic coefficients, generators or multipliers is required.
"""
from functools import lru_cache
import sympy as sp
from sympy.polys.rings import ring
from ordinary import rows

A,N,B,d,L,K,T,J,C,x=ring("N B d L K T J C x",sp.QQ)
v=x**2+2*T*(x-J)
h=1+2*J-(x+2*T-1)**2
M=K**2*T*(T-1)*J**2/4

def step(p,i,curvature):
    t=v*p.diff(x)-i*p*v.diff(x)
    if curvature:t+=(x+T)*p
    if i%2:t=t*h+v*p*h.diff(x)/2
    return N*t

def divide_v(f):
    q=A.zero
    while f:
        n=f.degree(x)
        assert n>=2
        lead=A.from_dict({m[:-1]+(n-2,):r for m,r in f.items() if m[-1]==n})
        f-=v*lead
        q+=lead
    return q

@lru_cache(None)
def exterior():
    k=[A.one];w=[x]
    for i in range(3):
        k.append(step(k[-1],i,True))
        w.append(step(w[-1],i+1,False))
    out=A.zero
    terms=0
    for e,r in rows()[0].items():
        if e[7]:continue
        terms+=1
        assert not any(e[9:17])
        ns=[e[1],*e[23:]]
        nk=e[17:23]
        power=e[0]+sum(nk)
        weight=sum(i*j for i,j in enumerate(nk,1))+sum(i*j for i,j in enumerate(ns,1))
        assert power%2==weight%2==0
        n=power//2
        m=e[2]-sum(ns)+e[8]+weight//2
        bp=-2*n-weight-3*e[2]+e[3]-e[4]-e[5]+3*sum(ns)-4*e[8]
        assert bp==-1 and min(4+n,4+n-weight,m)>=0
        assert not (any(nk[3:]) or any(ns[4:]))
        f=(2*r*sp.QQ(4)**(-n))*K**(4+n)*v**(4+n-weight)*M**m
        f*=L**e[4]*C**e[5]*(d+(B+L)/2)**e[6]*((B+L)/2)**e[8]
        for a,j in zip(k[1:]+w,list(nk[:3])+ns[:4]):f*=a**j
        odd=sum(nk[::2])+sum(ns[::2])
        out+=f*h**(odd//2)
    assert terms==103
    print("R, P1=0:",terms,"terms. 2 b kappa^4 v^4 R gives",len(out),"terms, degree",out.degree(x))
    for _ in range(3):out=divide_v(out)
    assert out.degree(x)==4
    print("After three exact divisions by v:",len(out),"terms, degree",out.degree(x))
    return out.as_expr()

n0,b0,d0,l0,k0,t0,j0,c0,x0=A.symbols
E=sp.Symbol('E')
def coefficient(f,n):return f.expand().coeff(x0,n)

def unit(ex):
    f=ex.xreplace({n0:1,k0:16*E,d0:2+6*E})
    a,b,c,r,h=[coefficient(f,j) for j in range(5)]
    assert not h
    T,J,L=t0,j0,l0
    assert not sp.expand(r+1048576*E**5*(b0+4*E*T+5*E+2*T+3))
    base=-4*E*T-5*E-2*T-3
    assert not sp.expand((2*E-1)*(6*E+3+base)-1+(2*E+1)*((4*T-1)*E-(2*T-1)))
    F=sp.cancel((a+2*T*J*c).subs(b0,base)/(-131072*E**4*T))
    G=sp.cancel((b-2*T*c).subs(b0,base)/(65536*E**4))
    assert not sp.expand(F-(64*E**2*(T-1)*(4*T-1)*J**2+
          8*E*J*(4*E*T*(4*T**2-T-2)-4*T*(2*T+1)*(T-1)+(4*T-3)*L)
          -2*(T-1)*(32*E*T**2+L**2)))
    assert not sp.expand(G-(32*E*T*(2*T*(T-1)-E*(4*T**2-7*T+2))*J+
          64*E*T**2*(E+T-1)+16*E*T*L+(2*T-1)*L**2))
    print("PASS N=1: leading coefficient, centre split, both real quadratics from the position row")
    X,y,z,u=sp.symbols('X y z u')
    q=(F-G).subs({E:(2*X+1)/(4*X+1),T:-X,J:X*y/(4*(2*X+1)),L:4*X*z/(4*X+1)})
    gap=sp.cancel(q*(4*X+1)**2/(4*X*X))
    q0=(y-3*z-1)**2+3*z*z+10*z+15
    q1=(4*z-y+4)**2+4*y*y-10*y+144
    q2=4*(y-2)**2+368
    assert not sp.expand(gap-q0-X*q1-X**2*q2-256*X**3)
    rr=8*T-6+2*u
    F,G=(f.subs({E:-sp.Rational(1,2),L:4*T+J*rr}) for f in (F,G))
    assert not sp.expand(F+G-4*J**2*(u**2+4*T-5))
    assert not sp.expand((2*G-J*((2*T-1)*(1+2*J)*rr**2+(u-1)**4)).subs(T,(5-u*u)/4))
    print("PASS N=1: positive difference, sum on the conic and strictly positive fourth power")

def parameterization():
    z,m,n,a,r=sp.symbols('z m n a r')
    d=2*m*n
    c=d+sp.S.Half+n-m**2
    T=m+sp.S.Half
    J=-n-sp.S.Half
    x=z-m
    y=z**2+z+c
    v=x**2+2*T*(x-J)
    h=1+2*J-(x+2*T-1)**2
    F=y*(z**2-z+c-2*d)+4*T*(T-1)*J**2
    G=z**2+m*z+n
    assert not sp.expand(F+x**2*h)
    assert not sp.expand(F.diff(z)/4-x*G)
    assert not sp.expand(y-v)
    assert not sp.expand(v+T*h-(1-T)*(x+2*T)**2)
    assert not sp.expand(d-sp.S.Half-((1-2*T)*J-T))
    F=z**4+a*z**2-2*d*z+r
    assert not sp.expand(sp.div(F*G**2,(F.diff(z)/4)**2,z)[0]-(z+m)**2-2*n)
    print("PASS quartic division, square factor, change of coordinates and sign identity")

def constant_defect():
    # Use independent implicit differentiation of Y^2=f(k).  Only R is used.
    from ordinary import A as jet_ring
    e,a,b,l,C,p0,p2,r,k,y=sp.symbols("e a b l C p0 p2 r k y")
    f=(r+e*k)*k**2-a*b*k**4-a**2
    def reduce(q):
        return sp.Add(*(coef*f**(i//2)*y**(i%2) for (i,),coef in sp.Poly(sp.expand(q),y).terms()))
    def derivatives(q):
        out=[q]
        for j in range(3):
            v=out[-1]
            out.append(reduce(v.diff(k)*y/k+v.diff(y)*f.diff(k)/(2*k)))
        return out
    ks=derivatives(k);ss=derivatives(y/(a*k**2))
    vals=[k,ss[0],a,b,l,C,p0,0,p2]+[0]*8+ks[1:]+[0]*3+ss[1:]+[0]*3
    g=sp.expand(reduce(rows()[0].as_expr().xreplace(dict(zip(jet_ring.symbols,vals)))))
    q=sp.Poly(g*k**2,k)
    assert q.degree()==4 and not q.as_expr().has(y)
    assert q.nth(0)==e**2/(4*a) and q.nth(1)==-e*l**2/(4*a)
    print("PASS exceptional row: k^2 R has degree 4, constant e^2/(4a), linear term -e lambda^2/(4a)")

if __name__=="__main__":
    parameterization()
    unit(exterior())
    constant_defect()
