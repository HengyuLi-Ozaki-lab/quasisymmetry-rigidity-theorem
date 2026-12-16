"""Equal-order torsion. Reconstruct the variations from the three ordinary
rows, without using the old large determinant or assumptions on the free
profile coefficients. The leading position and speed are hypotheses.
"""
from poleresidue import prepare, trans, g0, sp
if not __debug__:raise RuntimeError('Run without -O')
k,a,c,w,s,lam,K,P0,P1,P2,*_=map(lambda v:v.as_expr(),g0)
x,d,f,g,u4,u5,y,e,h,i,v4,v5=[v.as_expr() for v in g0[18:]]
z,U,A,B,C,L,E,F=sp.symbols('z U A B C L E F')
centre={x:2*w/3,y:2*w/3,d:-2*(c+w*w)/3,e:-2*(c+w*w)/3,U:-1}
labels={P0:c*lam/(2*a)-4,P1:0,P2:a*lam/2-2*a*a/c}
def layer(row,power):
    assert max(m[0]-m[4] for m in row)==power
    # k² = 1/(U z²), s = a U z (lambda z - 2 - a U z^3)
    # Retain the constant and first terms in z. In the top row the
    # old Y and DY must also be differentiated w.r.t. z.
    kept=[(m,t) for m,t in row.items() if m[0]-m[4]>=power-1]
    assert all(m[0]%2==0 and not any(m[20:24]+m[26:]) for m,t in kept)
    factors=[v.as_expr() for v in g0]
    factors[4]=a*U*(lam*z-2)
    factors[24]=y*(1+lam*z/2)
    factors[25]=e+lam*(e-y*y)*z/2
    compressed=sum(sp.Rational(t)*sp.prod(factors[j]**n for j,n in enumerate(m) if n and j)
       *U**(-m[0]//2)*z**(power+m[4]-m[0]) for m,t in kept)
    print('weight',power,'retained monomials',len(kept))
    return sp.expand(compressed).coeff(z,0),sp.expand(compressed).coeff(z,1)
def variation(pair):
    top,second=pair
    values=top.xreplace(centre).xreplace(labels)
    expr=sum(top.diff(xx)*q0 for xx,q0 in zip([x,y,d,e,U],[A,B,E+4*a*L/3,F+4*a*L/3,C]))+second*L
    return sp.expand(values), sp.expand(expr.xreplace(centre).xreplace(labels))
def physical(rows):
    pr,hr,gr=[layer(trans(row),power) for row,power in zip(rows,[2,3,2])]
    Z=sp.expand(pr[0].xreplace(centre))
    mat=sp.Matrix([Z.coeff(w,i) for i in range(3)]).jacobian([P0,P1,P2])
    assert mat.det()==-72*a**3*c**3
    assert sp.expand(Z-(sp.Matrix([[1,w,w*w]])*mat*sp.Matrix([t-v for t,v in labels.items()]))[0])==0
    assert sp.degree(Z,w)==2 and sp.expand(Z.xreplace(labels))==0
    print('PASS leading P, labels',labels)
    Zr,lr=variation(pr)
    Zh,lh=variation(hr)
    # Multiplication by -U before linearization removes any multiple of
    # the vanishing centre polynomial of the third row.
    Zg,lg=variation(tuple(-U*t for t in gr))
    assert Zr==Zh==0 and sp.degree(Zg,w)<=3
    print('PASS leading H vanishes, leading G has degree',sp.degree(Zg,w),'and must vanish by transcendence.')
    r=sp.expand(-3*lr/(4*a*a))
    q=sp.expand(3*lh/(4*a**3))
    b=sp.expand(3*lg/(8*a**4)+(13-(c-2*w**2)*lam/(2*a))*r-3*q)
    R=6*a-c*lam/3+4*lam*w*w/9
    S=sp.expand(q.coeff(L)/3)
    P=b.coeff(L)
    assert sp.degree(S,w)<=2 and sp.degree(P,w)<=2
    assert sp.expand(r-(3*E-12*F+19*w*A-46*w*B+(-5*c+10*w*w)*C+3*R*L))==0
    assert sp.expand(q-(12*E-3*F+18*w*A-81*w*B+(-6*c+22*w*w)*C+3*S*L))==0
    assert sp.expand(b-(13*w*A-40*w*B+(-2*c+21*w*w)*C+P*L))==0
    print('PASS three first variations. Coefficients of L after normalization')
    for name,v in zip(['R','S','P'],[R,S,P]):print(name,sp.collect(v,w))
    # Solve the first two variations. The last row comes from D U.
    X1=(R-4*S)/15
    Y1=(4*R-S)/15
    assert sp.expand(4*Y1-X1-R)==0
    sol=sp.solve([r,q],[E,F])
    assert sp.expand(45*sol[E]-(-53*w*A+278*w*B+(19*c-78*w*w)*C+45*X1*L))==0
    assert sp.expand(45*sol[F]-(58*w*A-103*w*B+(-14*c+18*w*w)*C+45*Y1*L))==0
    print('PASS derivative system, 4V-U=R.')
def rational():
    t=sp.Symbol('t')
    M=sp.Matrix([[-53*w,278*w,19*c-78*w*w],[58*w,-103*w,-14*c+18*w*w],[90,-90,0]])
    D=sp.diag(1,1,w)
    N=sp.Matrix([[-23,278,19*t-78],[58,-73,18-14*t],[90,-90,-15-45*t]])
    b=sp.Matrix([[13,-40,21-2*t]])
    N0=M+30*w*sp.eye(3)
    assert ((D*N0-45*(c+w*w)*D.diff(w))/w-N.subs(t,c/w**2)*D).applyfunc(sp.cancel)==sp.zeros(3)
    assert (w*b.subs(t,c/w**2)*D).applyfunc(sp.expand)==sp.Matrix([[13*w,-40*w,21*w*w-2*c]])
    rows=[b]
    for _ in range(2):
        rows.append((90*t*(1+t)*rows[-1].diff(t)+rows[-1]*N).applyfunc(sp.expand))
    Q=sp.Matrix.vstack(*rows)
    for j,expected in [(-1,4),(0,3)]:
        mat=Q.subs(t,j)
        assert mat==sp.Matrix.vstack(*[b*N**r for r in range(3)]).subs(t,j)
        assert mat.det()%7==expected
        print('PASS at t =',j,mat.applyfunc(lambda r:r%7),'det mod 7 =',expected)
    X0,X1,Z0=sp.symbols('X0 X1 Z0')
    ans=sp.Matrix([X0+X1*w,X0+(X1+Z0/3)*w,Z0])
    u,v,zero=-(c+w*w)*ans.diff(w)-N0*ans/45
    assert sp.expand(zero)==0
    assert sp.expand((4*v-u)-((4*w*w-3*c)*(X1-Z0/9)+7*w*X0))==0
    print('PASS all affine solutions give 4V-U=(4w²-3c)(X1-Z0/9)+7wX0.')
if __name__=='__main__':
    rational()
    physical(prepare())
    print('PASS equal torsion calculation, conditional on the leading limits in the manuscript.')
