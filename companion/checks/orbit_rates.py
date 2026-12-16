"""Two non-unit speeds. Rational elimination with the real signs of the orbit."""
from orbit import exterior,sp,n0 as N,b0 as B,d0 as d,l0 as L,k0 as K,t0 as T,j0 as J,c0 as C,x0 as x
from sympy import Rational as Q
u,z=sp.symbols("u z")
def local(n):
    if n==Q(2,3):
        e=-1
        a=-(91*B+28*L-356)/504
        b=-(35*B+28*L-76)/112
    elif n==Q(7,16):
        e=Q(1,32)
        a=-(1027091*B-147600*L+1737884)/58791950
        b=(2606288*B-8141575*L-3386464)/58791950
    else:raise ValueError(n)
    k=16*e/(n-2)**2
    slope=2*n*e*(1-T)/(n-2)
    step=slope/(n-2)-L/2-2*n*e/(n-2)**2+k*((1-2*T)*J-T)*(1-n)/4
    mat,rhs=sp.linear_eq_to_matrix([a-slope,b-step],B,L)
    assert mat.det()
    bq,lq=mat.inv()*rhs
    print("N",n,"det",mat.det(),"kappa",k,"d",2*n+(8*n-2)*e)
    print("B =",sp.factor(bq),"L =",sp.factor(lq))
    return {N:n,d:2*n+(8*n-2)*e,K:k,B:bq,L:lq}
def eq(ex,n):
    row=sp.Poly(ex.xreplace(local(n)),x)
    assert row.degree()==2
    c,b,a=row.all_coeffs()
    p,q=[sp.Poly(f,J,T).primitive()[1].as_expr() for f in (a+2*T*J*c,b-2*T*c)]
    assert not (p.has(C) or q.has(C))
    assert sp.degree(p,J)==3 and sp.degree(q,J)==2
    rem=sp.prem(p,q,J)
    assert sp.degree(rem,J)==1
    aa=rem.coeff(J,1)
    bb=rem.coeff(J,0)
    # No division by the leading coefficient specialized at an unknown root.
    return p,q,aa,bb
def charpolys(ex,n):
    p,q,a,b=eq(ex,n)
    phi=sp.Poly(sp.resultant(p,q,J),T)
    assert phi
    E=phi.sqf_part()
    psi=sp.Poly(a*(a-2*b),T).rem(E)
    print("degrees resultant, squarefree, test",phi.degree(),E.degree(),psi.degree())
    print("common degree",sp.gcd(psi,E).degree())
    return E,psi
def variation(f,g):
    polys=[f,g]
    while True:
        rem=-polys[-2].rem(polys[-1])
        if not rem:break
        polys.append(rem.primitive()[1])
    vs=[]
    for func in (lambda q:q.eval(0),lambda q:q.LC()):
        signs=[sp.sign(func(q)) for q in polys if func(q)]
        vs.append(sum(a!=b for a,b in zip(signs,signs[1:])))
    return vs
def signs(ex,n):
    E,psi=charpolys(ex,n)
    f=sp.Poly(E.as_expr().subs(T,1+z if n==Q(2,3) else -z),z,domain=sp.QQ)
    g=sp.Poly(psi.as_expr().subs(T,1+z if n==Q(2,3) else -z),z,domain=sp.QQ)
    while not f.eval(0):f=f.exquo(sp.Poly(z,z,domain=sp.QQ))
    r=(f.diff()*g).rem(f)
    assert E.degree()==15 and f.degree()==15 and f.eval(0) and f.gcd(r).degree()==0
    A,B=variation(f,f.diff()),variation(f,r)
    assert (A,B)==(([5,4],[6,7]) if n==Q(2,3) else ([6,5],[8,9]))
    assert A[0]-A[1]==1 and B[0]-B[1]==-1
    print("variations at zero and positive infinity",A,B)
    print("PASS unique admissible resultant root requires 1+2J < 0")
if __name__=="__main__":
    ex=exterior()
    for n in (Q(2,3),Q(7,16)):signs(ex,n)
