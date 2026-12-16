"""Case 3 computed from the three position equations.

No coefficient list or prior elimination is read. The first scale beta
makes the abscissa one. The derivative scale is an independent parameter.
We take derivatives BEFORE reduction, with both parameters frozen.
"""
from collections import defaultdict
from functools import cache
from poleresidue import sp, ringA, ko, aa, cc, w, s as sz, y, DY, inv, g0, prepare
if not __debug__:raise RuntimeError("Run without -O")

def process(rows):
    # Here slots 24,... are DZ, D²Z,..., rather than Y, DY,...
    def chain(t):
        out=[t]
        for _ in range(6):
            t=sum((t.diff(z)*r for z,r in DY if z!=sz),ringA.zero)+t.diff(sz)*y
            out.append(t)
        return out
    v=[ko,w*inv(aa),aa,cc*inv(aa),*g0[5:18],*chain(ko)[1:],*chain(w*inv(aa))[1:]]
    @cache
    def factor(i,n):
        if n<0:return inv(v[i])**(-n)
        return v[i]**n
    def transform(poly):
        out=ringA.zero
        for terms,coef in poly.items():
            mon=ringA.ground_new(coef)
            for i,n in enumerate(terms):
                if n:mon*=factor(i,n)
            out+=mon
        return out
    return tuple(map(transform,rows))

a,c,W,lam,*par=sp.symbols("a c W lam K P0 P1 P2 m0 m1 m2 f0 f1 f2 f3 n2")
XX=sp.symbols("x d f z m l j")
YY=sp.symbols("s p q r n h k")
x,d,f,z,m,l,j=XX
s,p,q,r,n,h,k=YY
E,T,beta,nu=sp.symbols("E T beta nu")
inputs=[sp.S.One,a,c,W,s,lam,*par,*[i/(2*a) for i in XX[:6]],*YY[1:7]]
assert len(inputs)==len(g0)
def chart(poly,lt,ht,fac):
    out=defaultdict(int)
    for ex,coeff in poly.items():
        assert ex[0]%2==0
        depth=sum(t*(i%6+1) for i,t in enumerate(ex[18:]))
        horiz=sum(ex[18:24])
        vert=ex[4]+sum(ex[24:])
        ie=ht-depth+horiz
        it=lt+ht-depth-ex[0]//2
        ib=ht+2-depth-vert
        assert min(ie,ib,it)>=0
        assert (ib==0)==(it==0)
        # Bounds on the unknown jets. With derivative number as
        # weight, no term above order 3 occurs in any initial row.
        wt=depth-horiz
        assert wt<=ht and not any(ex[i] for i in (22,23,27,28,29))
        out[ib,it]+=sp.Rational(coeff)*fac*(a*E)**ie*sp.prod(t**n for t,n in zip(inputs,ex) if n)
    return dict(out)
def make(rows):
    zrows=process(rows)
    assert [len(t) for t in zrows]==[75,220,762]
    assert [max(j%6+int(j>=6) for m0 in t for j,b0 in enumerate(m0[18:]) if b0) for t in zrows]==[2,3,3]
    return [chart(u,*params) for u,params in zip(zrows,[
        (2,2,sp.Rational(1,4)),(2,3,1/(4*a)),(1,4,1/(8*a*a))])]
def delta(t):
    assert not t.has(j,k),'need a seventh pair'
    return sp.expand(sum(t.diff(u)*(v-E*x*u) for u,v in zip(XX,XX[1:]))+
        sum(t.diff(u)*v for u,v in zip(YY,YY[1:]))-t.diff(T)*E*x*T+
        t.diff(E)*E**2*x+t.diff(W)*a*E*T*(s-beta*(c+W**2)))
def jets(triple,correction=False):
    result=[]
    for t,deg in zip(triple,(4,3,3)):
        result.append(t)
        for _ in range(deg):
            t=delta(t)
            if correction:
                # Only the coefficient of beta*T is needed.
                t=sp.expand(t.xreplace({T:0,beta:0})-E*x*result[-1])
            result.append(t)
    return result
pivots=[1,2,7,3,8,4,9,5,10]
indices=[0,1,5,2,6,3,7,4,8]
unknowns=list(XX[1:]+YY[2:])
def closed(rows,scale):
    g=[sp.expand(t.xreplace({x:1,s:0,E:scale})) for t in rows]
    vals={}
    for i,col in zip(indices,pivots):
        var=unknowns[col]
        expr=sp.expand(g[i].xreplace(vals))
        piv=expr.coeff(var,1)
        assert piv in (1,-1)
        vals[var]=sp.expand(-expr.xreplace({var:0})/piv)
        assert sp.expand(expr.xreplace(vals))==0
    return [sp.expand(t.xreplace(vals)) for t in g[9:]],vals

def auxiliary(rows):
    P,P1,P2,P3,P4,H,H1,H2,H3,G,G1,G2,G3=rows
    N=x*x+s*s
    L=x*d+s*p
    C=s*d-x*p
    J=s*f-x*q
    bb=sp.expand(N*G1-L*P2-C*H1-3*(x*z+s*r+d*f+p*q)*P-
                 3*J*H+6*L*G+(d*d+p*p)*P1)
    assert bb.coeff(E,0)==0
    F=sp.expand(bb/E)
    return F,delta(F)
def infinity(rows):
    F,F1=auxiliary(rows)
    (eq0,eq1,eq2),vals=closed(rows[:10]+[F,F1],0)
    assert sp.expand(eq0-((q-2*d*p)**2+4*d**4))==0
    assert sp.expand(2*eq1-(13*d**4+14*d*d*p*p+20*d*p*q+p**4-9*q*q))==0
    assert sp.expand(-2*eq2-(39*d**5+50*d**3*p*p-40*d*d*p*q+11*d*p**4-11*d*q*q-12*p**3*q))==0
    i=sp.I
    t=sp.Symbol('t')
    test={d:1,p:i*t,q:2*i*(t+1)}
    assert sp.expand(2*eq1.xreplace(test)-(t+1)*(t**3-t**2-17*t+49))==0
    assert sp.expand(2*eq2.xreplace(test)-(t+1)**2*(13*t**2-2*t-83))==0
    assert sp.gcd(t**3-t**2-17*t+49,(t+1)*(13*t**2-2*t-83))==1
    assert all(sp.expand(t.xreplace({d:i*p,q:0}))==0 for t in vals.values())
    print('PASS E=0. First entry d=0 impossible. With d=1 the two residual polynomials have monic gcd t+1.')
    v=sp.Symbol('v')
    base={x:1,s:0,d:i,p:1,f:0,q:0,z:0,r:0,m:0,n:0,l:0,h:0,E:0}
    deviations=[d,f,q,z,r,m,n,l,h,E]
    eqns=[rows[t] for t in (0,1,5,6,9,10,3,7)]+[F,F1]
    linear=sp.Matrix(eqns).jacobian(deviations).xreplace(base)
    vec=sp.Matrix([v,*deviations[1:]])
    sol={f:i*q+5*i*E/2,m:0,n:0,r:-7*i*E/2,z:E/2,v:-3*E/4-q/2,l:0,h:0}
    assert linear[:8,[0,1,3,4,5,6,7,8]].det()!=0
    assert (linear*vec).xreplace(sol).applyfunc(sp.expand)==sp.Matrix([0]*8+[16*i*q+27*i*E,3*E])
    print('PASS E=0. Two last linearized rows i(16 q+27 E), 3 E. Determinant',linear.det())
    print('last derivative',sp.expand((linear*vec)[9]))

def eliminate(rows):
    pol,vals=closed(rows,1)
    U,V,R=sp.symbols("U V R")
    def even(u):
        out=0
        for (i,j1,j2),z0 in sp.Poly(u,d,p,q).terms():
            assert (j1-j2)%2==0
            out+=z0*d**i*U**(j1//2)*V**(j1%2)*R**(j2//2)
        assert sp.expand(out.subs({U:p*p,V:p*q,R:q*q})-u)==0
        return out
    block=[even(t) for t in pol]+[U*R-V*V]
    assert block[0].coeff(R)==1
    rhs=-block[0].xreplace({R:0})
    box=[sp.expand(t.xreplace({R:rhs})) for t in block[1:]]
    assert [sp.degree(t,V) for t in box]==[1,1,1,2]
    res=[sp.resultant(box[i],box[h0],V) for i,h0 in [(0,1),(0,3),(1,2)]]
    assert [sp.degree(t,U) for t in res]==[3,4,4]
    dr=[sp.Poly(sp.resultant(res[0],z,U),d,domain=sp.QQ) for z in res[1:]]
    assert [t.degree() for t in dr]==[23,23]
    assert dr[0].gcd(dr[1]).monic().as_expr()==d
    at0=[sp.Poly(z.xreplace({d:0}),U,domain=sp.QQ) for z in res[:2]]
    assert at0[0].gcd(at0[1]).monic().as_expr()==U-sp.Rational(1,2)
    assert sp.expand(box[0].xreplace({d:0,U:sp.Rational(1,2)})+sp.Rational(23,4)*(V+sp.Rational(3,2)))==0
    print('PASS E=1. Two univariate resultants of degree 23, gcd d. At d=0, gcd U-1/2 and V=-3/2.')
    print('gcd degrees incl. remainders',[r0.degree() for r0 in dr[0].subresultants(dr[1])])
    return vals
def motion(t):
    return sp.expand(s*(s-nu)*t.diff(x)+x*(nu-s)*t.diff(s))
def red(t):
    return sp.rem(sp.expand(t),nu**2-sp.Rational(1,2),nu)
def finite(tab,rows):
    closedvals=eliminate(rows)
    # The two lists attached to the moving centre
    left=[x]
    right=[s]
    for _ in range(6):
        left.append(motion(left[-1]))
        right.append(sp.expand(motion(right[-1])-x*right[-1]))
    point=dict(zip(XX+YY,left+right))|{E:sp.S.One}
    C=nu**2-(x*x+s*s)/2
    Q=(x*x+s*s)*(-s*s+s*nu+2*x*x)/2
    for t,t0 in zip((rows[0],rows[5],rows[9]),(0,0,C*Q)):
        assert sp.expand(t.xreplace(point)-t0)==0
    # Every principal row has degree -2 under (E,X,Y) -> (uE,X/u,Y/u).
    for t in rows:
        assert sp.expand(E*t.diff(E)-sum(g*t.diff(g) for g in XX+YY)+2*t)==0
    at={g:red(t.xreplace({x:1,s:0})) for g,t in point.items()}
    assert all(red(t.xreplace({d:0,p:nu,q:-3*nu})-at[var])==0 for var,t in closedvals.items())
    cofs=[0]*9
    for _ in range(4):
        cofs.append(red(Q.xreplace({x:1,s:0})))
        Q=sp.expand(motion(Q)-2*x*Q)
    assert cofs[9:]==[1,-sp.Rational(7,4),sp.Rational(5,4),sp.Rational(89,8)]
    print('PASS moving centre P=H=0 and G=(nu²-(x²+s²)/2)(x²+s²)(2x²+s nu-s²)/2.')
    print('quotient values',cofs[9:])
    for u in tab:
        J=u[1,1]
        assert sp.expand(E*J.diff(E)-sum(g*J.diff(g) for g in XX+YY)+J)==0
    corrections=jets([t[1,1] for t in tab],True)
    coeff=[(5,4),(-13,2),(243,8),(-1001,8),(6435,16),
           (-15,4),(61,4),(-527,8),(2281,8),(-145,48),(1631,48),
           (-19763,96),(93737,96)]
    for i,(num,den) in enumerate(coeff):
        expect=a*W*sp.Rational(num,den)*(nu if 5<=i<9 else 1)-a*lam*nu*cofs[i]
        assert sp.expand(red(corrections[i].xreplace(at))-expect)==0
    print('PASS all 13 entries of the correction column including the lambda terms')
    J=sp.Matrix(rows).jacobian(unknowns).xreplace(at)
    mat=J.row_join(sp.Matrix(cofs)).row_join(sp.Matrix(corrections).xreplace(at))
    mat[:,6:11]*=nu
    mat[5:9,:]*=nu
    mat=mat.applyfunc(red)
    tri=mat[indices,pivots]
    assert tri.is_lower and list(tri.diagonal())==[1,1,-sp.Rational(1,2),1,-sp.Rational(1,2),1,-sp.Rational(1,2),1,-sp.Rational(1,2)]
    free=[0,6,11,12]
    test=8*(mat[9:,free]-mat[9:,pivots]*tri.inv()*mat[indices,free])
    test[:,3]=((test[:,3]+a*lam*nu*test[:,2])/(a*W)).applyfunc(sp.cancel)
    assert test==sp.Matrix([[44,-10,8,48],[-120,22,-14,-84],[286,-33,10,50],[-384,-47,89,608]])
    assert test.det()==-96
    print('PASS nine pivots',list(tri.diagonal()))
    print('PASS 4 by 4 after unit changes',test,'determinant',test.det())

def main(raw=None):
    if raw is None:raw=prepare()
    tab=make(raw)
    assert [len(t) for t in tab]==[18,25,36]
    for name,t in zip('PHG',tab):
        print(name,'number of bidegrees',len(t),'retained',[(i,j) for i,j in t if (i,j) in [(0,0),(1,1)]])
        print('principal',sp.factor(t[0,0]))
        print('next',sp.factor(t[1,1]))
    P,H,G=[sp.expand(t[0,0]) for t in tab]
    assert P.coeff(E,2)==x*x*s*s and sp.degree(P,E)==2
    assert H.coeff(E,3)==-2*s*x**4 and sp.degree(H,E)==3
    assert 12*G.coeff(E,3).expand()==-3*d*s**4+151*d*s*s*x*x+42*d*x**4+78*p*s**3*x+209*p*s*x**3
    assert 12*G.coeff(E,4).expand()==36*s**4*x*x+29*s*s*x**4-6*x**6 and sp.degree(G,E)==4
    print('PASS all exponents, bidegrees, order, higher coefficients and regularity tests.')
    rows=jets([t[0,0] for t in tab])
    infinity(rows)
    finite(tab,rows)
    print('PASS complete computational tests in the radial chart, case 3')
if __name__=='__main__':main()
