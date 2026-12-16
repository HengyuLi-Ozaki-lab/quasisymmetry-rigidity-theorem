"""Recover the bounded-torsion calculation from ordinary position jets.
t,f,j,i here stand for tau and its first three derivatives. M,N are the
two profile constants d,n. Inputs are bounded torsion, transcendental w and [X]=w.
"""
if not __debug__:raise RuntimeError("Run without -O")
from radial_chart import process,prepare,sp,g0,ringA,inv
k,a,c,w,s,l,K,p,q,r,m0,m1,m2,f0,f1,f2,f3,n,x,d,u,v,_,__,t,f,j,i,_,__=[z.as_expr() for z in g0]
M,N,T=sp.symbols('M N T')
labels={p:c*l/(2*a),q:sp.S.Zero,r:a*l/2-2*a*a/c,m0:2+M/a-c*m2/a**2,
f1:3*m1+c*f3/a**2,f2:(a*c*l+16*c*m2+a*M-28*a*a)/(4*c),K:l+2*M/c,
n:(2*c*N-2*c**2*l**2+5*c*M*l+2*c*a*l-6*M*a)/c**2}
labels[f0]=(-c*l/(2*a)+sp.Rational(19,3)+2*m0+c*(f2-4*m2)/a**2).xreplace(labels)
def repl():
    kk,aa,cc,ww,ss,ll=g0[:6]
    tt=g0[24]
    xi=inv(kk)**2
    rate=[(kk,kk*g0[18])]+list(zip(g0[18:23],g0[19:24]))+list(zip(g0[24:29],g0[25:30]))
    zj=[aa*xi*(ll-2*tt-aa*xi)]
    for _ in range(6):zj.append(sum((zj[-1].diff(z)*r0 for z,r0 in rate),ringA.zero))
    return zj
def parts(row):
    zj=repl()
    out=ringA.zero
    for m,b in row.items():
        assert m[0]%2==0
        if m[0]-2*(m[4]+sum(m[24:])) < -2:continue
        init=list(m);init[4]=0;init[24:]=[0]*6
        piece=ringA.from_dict({tuple(init):b})
        for exponent,val in zip([m[4],*m[24:]],zj):
            if exponent:piece*=val**exponent
        out+=piece
    assert max(m[0] for m in out)<=2
    assert all(not any(m[22:24]+m[28:]) for m in out if m[0]>=-2)
    print('terms at powers -1,0,1 of xi before profile substitution:',
          [sum(m[0]==p0 for m in out) for p0 in (2,0,-2)])
    for power in (2,0,-2):
        val=ringA.from_dict({m:b for m,b in out.items() if m[0]==power}).as_expr()/k**power
        yield sp.expand(val)
def match(P,H,G):
    centre={x:w,d:-c-w*w}
    pt=sp.expand(P.xreplace(centre))
    def square(poly,indices,variables,det):
        assert sp.Poly(poly,*variables).total_degree()==1
        jac=sp.Matrix([poly.coeff(w,h0) for h0 in indices]).jacobian(variables)
        assert jac.det()==det
        print('PASS coefficient columns',variables,'at powers',indices,'determinant',det)
    square(pt,[0,1,2],[p,q,r],72*a**3*c**3)
    first={v:labels[v] for v in [p,q,r]}
    assert sp.expand(pt.xreplace(first))==0
    gt=sp.expand(G.xreplace(centre).xreplace(first))
    square(gt,[0,2,3],[K,f0,f1],-3456*a**10*c**2)
    second={**first,m0:labels[m0],K:labels[K],f1:labels[f1],
            f0:-c*l/(2*a)+sp.Rational(19,3)+2*labels[m0]+c*(f2-4*m2)/a**2}
    assert sp.expand(gt.xreplace(second))==0
    H0=sp.expand(H.xreplace(centre).xreplace(second)/(4*a**3))
    F=(4*c*f2-a*c*l-16*c*m2-a*M+28*a*a)/(2*a*c)
    assert sp.expand(H0-j+w*f+F*(w*w+c))==0
    assert sp.expand(F.xreplace({f2:labels[f2]}))==0
    print('PASS scalar differential equation for the leading derivative of torsion')
def variation(rows):
    raw=[list(parts(row)) for row in process(rows)]
    match(*[row[0] for row in raw])
    P,H,G=[[sp.expand(r0.xreplace(labels)) for r0 in row] for row in raw]
    P=[sp.expand(p0/(4*a*a)) for p0 in P]
    H=[sp.expand(h0/(4*a**3)) for h0 in H]
    G=[sp.expand((g1/(4*a**3)-(6*a-(c-2*w*w)*l)*p1)/(2*a)) for g1,p1 in zip(G,P)]
    um=c*(2*c*T*T-c*T*l-2*a*T+2*a*l)/a
    un=-2*um*T-2*c*T*T+4*c*T*l
    xs=[w];ls=[-T*T*w]
    for _ in range(3):
        ls.append(sp.expand(-(c+w*w)*ls[-1].diff(w)-2*w*ls[-1]+a*(l-2*T)*xs[-1].diff(w)))
        xs.append(sp.expand(-(c+w*w)*xs[-1].diff(w)))
    jets=[x,d,u,v]
    zero=dict(zip(jets,xs))
    cold={**zero,t:T,f:0,j:0,i:0,M:um,N:un}
    R=c*t*t+6*w*f*t-c*l*t+4*f*f-3*l*f*w+a*l-a*M/c
    J=(2*c-w*w)*t*t-8*w*f*t+(2*M-4*c*l)*t+(12*c*l-7*M)*f*w/c+N
    assert sp.expand(P[0]-(d+3*w*x+c-2*w*w))==0
    assert sp.expand(G[0]-(x-w)*(3*(x-w)-w))==0
    assert sp.expand(H[0].xreplace(zero)-(j-w*f))==0
    assert sp.expand(P[1].xreplace({**zero,j:w*f})-R)==0
    assert sp.expand(G[1].xreplace({**zero,j:w*f})-J)==0
    print('PASS leading rows, constant R and J at the moving centre')
    def lift(row,h0):
        return sp.expand((row[1]+sum(q*row[0].diff(y) for q,y in zip(ls,jets))+h0*row[0].diff(j)).xreplace(cold))
    hh=-lift(H,0)
    rr=lift(P[1:],hh)
    jj=lift(G[1:],hh)
    for name,obj,lim in zip(['h','r','j'],[hh,rr,jj],[2,2,4]):
        assert all(order[0]%2==0 and order[0]<=lim for order in sp.Poly(obj,w).monoms())
        print('PASS',name,'even, degree at most',lim,'leading term',sp.factor(obj.coeff(w,lim)))
    assert sp.expand(hh.coeff(w,2)+8*(a+T**3))==0
    assert sp.expand(jj.coeff(w,4)+33*T*T)==0
    assert rr.subs(T,0).coeff(w,2)==6*a*l and jj.subs(T,0).coeff(w,2)==7*a*l
    assert hh.subs({T:0,l:0,w:0})==-3*c*a
    v0=w*f
    uu=c*t+v0
    B=4*M*uu-M*a+2*N*c+6*uu**2-2*uu*a-9*uu*c*l+2*a*c*l
    C=c*(2*M*uu+N*c+2*uu**2-4*uu*c*l)
    L=2*(-9*M-12*uu+a+15*c*l)
    assert sp.expand(B.xreplace(cold))==sp.expand(C.xreplace(cold))==0
    P0=(18*w*w-6*c)*v0**2+w*w*L*v0+w*w*B+C
    D0J=-(c+w*w)*J.diff(w)+f*J.diff(t)+w*f*J.diff(f)
    assert sp.expand(P0-c*(w*D0J+(2*w*w+c)*J+w*w*(a*(l-2*t)+R)))==0
    # Differentiate xi*g = W*y-J and eliminate Dg to recover P/xi.
    xi,g,y,W1,er,Dtg,hs=sp.symbols("xi g y W1 er Dtg hs")
    Y=w+xi*y
    Dy=-w*y-a*(l-2*t)-R+xi*(2*y*y+a*a-er)
    residual=(-c-w*w+xi*W1)*y+w*Dy-D0J-xi*(W1*J.diff(w)+hs*J.diff(f))-xi*(Dtg-2*Y*g)
    rhs=c*(-c*g-w*Dtg+w*W1*(y-J.diff(w))+w*w*(2*y*y+a*a-er)-w*hs*J.diff(f)+2*w*(Y-w)*g)
    assert sp.expand(P0-xi*rhs+c*w*residual+c*(2*w*w+c)*(w*y-J-xi*g))==0
    gg=3*ls[0]**2+jj
    e0=sp.expand(rhs.xreplace({y:ls[0],g:gg,Dtg:-(c+w*w)*gg.diff(w),W1:a*(l-2*T),hs:hh,er:rr,xi:0}).xreplace(cold))
    assert all(order[0]%2==0 and order[0]<=6 for order in sp.Poly(e0,w).monoms())
    assert e0.coeff(w,6)==-132*c*T**2 and e0.coeff(w,4).subs(T,0)==-8*c*a*l
    print('PASS product identity, differentiated identity and the two leading coefficients of e.')
    z=sp.Symbol('z')
    b=sp.Matrix([[18*z-6*c,z,z,1]])
    A0=sp.diag(2*c,c,0,0)
    for m,pivot,col in [(0,2*z*(z+c),2),(2*c+4*z,3*c*c*z,1),(3*c+2*z,192*c**3*z,0)]:
        b=(2*z*(z+c)*b.diff(z)+b*A0-m*b).applyfunc(sp.expand)
        assert sp.expand(b[col]-pivot)==0 and all(b[r]==0 for r in range(col+1,4))
        print('PASS pivot at column',col+1,sp.factor(b[col]))
    # Check the z^2 balance at T=0 and the final scalar test.
    L0=sp.expand(L.xreplace(cold).subs(T,0))
    Bp=sp.expand((B.diff(t)/c).xreplace(cold).subs(T,0))
    assert sp.expand(L0+Bp+7*c*l)==0 and L0.subs(l,0)==2*a
    assert sp.expand(-hh.subs(T,0).coeff(w,2)*(L0+Bp)/4+14*c*a*l)==0
    alpha=sp.Symbol('alpha')
    scalar=2*z*(z+c)*alpha+(2*z-c)*alpha*z+z*hh.subs({T:0,l:0,w:sp.sqrt(z)})*2*a
    assert sp.expand(scalar-(4*alpha-16*a*a)*z*z-c*(alpha-6*a*a)*z)==0
    print('PASS scalar contradiction, conditional on integral torsion and [X]=w.')
if __name__=='__main__':variation(prepare())
