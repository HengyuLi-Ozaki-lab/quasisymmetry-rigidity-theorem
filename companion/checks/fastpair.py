"""Reconstruct the two projected equations and the energy test at a fast pole.
All calculations are over Q and Q(i). No samples or prior coefficient tables.
The full ordinary coefficients can be passed in by the common check runner.
"""
from ordinary import sp as S
from poleresidue import trans, prepare

if not __debug__:raise RuntimeError('Run without -O')
x,y,d,p,f,q,z,r,m,n,u,T = S.symbols("x s d p f q z r m n u T")
a,c,w=S.symbols("a c w")
other=S.symbols("lam K P0 P1 P2 m0 m1 m2 f0 f1 f2 f3 n2")
def extract(row,scaleT,scaleMu,fac,width):
    # Start with unshifted variables. For a monomial containing N factors
    # from the X chain every Y derivative can add at most one factor of ux.
    accum=[0,0,0]
    for ex,co in row.items():
        assert ex[0]%2==0
        N=sum(ex[18:24])
        j=sum((i%6+1)*z0 for i,z0 in enumerate(ex[18:]))
        power=scaleMu-j+N
        shift=scaleT-ex[0]//2+power-N
        assert power>=0 and shift>=0 and N<=power+width
        if power>2 or (power==2 and shift):continue
        inputs=[S.S.One,a,c,w,y,*other,x/(2*a),d/(2*a),f/(2*a),z/(2*a),None,None,
                p/y+u*x,q/y-p**2/y**2+u*d,r/y-3*p*q/y**2+2*p**3/y**3+u*f,
                None,None,None]
        assert len(ex)==len(inputs)
        term=S.Rational(co)*S.prod(t**j for t,j in zip(inputs,ex) if j)*a**power*fac*T**shift
        accum[power]+=term
    full=S.expand(sum(v*u**i for i,v in enumerate(accum)))
    def change(h):
        return S.expand(S.cancel(h).subs({x:x+2*T*a*w,y:y+T**2*a**2}))
    return (change(full.coeff(u,0)),change(full.coeff(u,1)),
            S.expand(full.coeff(u,2).subs(T,0)))

x0=x+2*T*a*w
y0=y+T**2*a**2
def jet(P):
    # On graded expressions apply mu D minus degree times D mu.
    table={x:d-u*(x0*x+2*a*a*T**2*(y0-c-w*w)),y:p+u*2*x0*T**2*a**2,
           d:f-u*x0*d,p:q,f:z-u*x0*f,q:r,z:m-u*x0*z,r:n,
           T:-u*x0*T,w:u*a*T*(y0-c-w*w),u:x0*u**2}
    return S.expand(sum(S.diff(P,h)*v for h,v in table.items()))

A=x*x+y*y
L=x*d+y*p
C=y*d-x*p
J=y*f-x*q
def combine(P,H,G):
    P1=jet(P)
    P2=jet(P1)
    H1=jet(H)
    G1=jet(G)
    B=S.expand(A*G1-L*P2-C*H1-3*(x*z+y*r+d*f+p*q)*P-3*J*H+6*L*G+(d*d+p*p)*P1)
    return [P,P1,P2,H,H1,G,G1],B

def main(raw=None):
    if raw is None:raw=prepare()
    rows=list(map(trans,raw))
    polar=[extract(o,*v) for o,v in zip(rows,[(2,2,S.Rational(1,4),2),(2,3,1/(4*a),1),(1,4,1/(8*a**2),2)])]
    b0=[d**2+p**2+x*f+y*q,y*z-x*r-d*q+f*p,d*z+f*f+p*r+q*q]
    b1=[d*y*y-d*x*x+3*p*y*x,-x*(6*d*p-f*y+4*q*x),
        (-15*d**3+6*d*f*x+3*d*p**2-6*d*q*y-15*f*p*y+87*p*q*x+20*r*y*x+14*x*x*z)/6]
    b2=[x**2*y**2,-x**2*(6*d*y+5*p*x),
        -(17*d**2*x**2+12*d**2*y**2-224*d*p*x*y+37*f*x**3-46*f*x*y**2-
          221*p**2*x**2-48*p**2*y**2-149*q*x**2*y)/12]
    for j,(h0,h1,h2) in enumerate(polar):
        assert h0==S.expand(b0[j])
        assert S.expand(h1.subs(T,0)-b1[j])==0
        assert S.expand(h2-b2[j])==0
        print('PHG'[j],'coefficient of u, full T dependence',S.collect(h1,T))
    print('PASS exponents incl. x at a pole, all constant and linear orders and the second order at T=0')
    rs,B=combine(*(h0+u*h1+u**2*h2 for h0,h1,h2 in polar))
    assert B.coeff(u,0)==0
    turn={d:-y*p/x,f:-p*p/x,q:-p*p*y/x**2,z:y*p**3/x**3,r:-p**3/x**2,
          m:p**4/x**3,n:p**4*y/x**4}
    assert S.cancel(B.coeff(u,1).subs(T,0).subs(turn)-p**4*A**2/(2*x**3))==0
    print('PASS principal identity. Rotating correction p^4 (x^2+s^2)^2/(2 x^3)')
    i=S.I
    centre={d:i*p,z:0,r:0,m:0,n:0,f:0,q:0}
    assert S.expand(B.coeff(u,1).subs(centre))==0
    print('PASS B/u at null velocity vanishes for every T, before first variation')
    delta=S.Symbol('v')
    def linear(h):
        eps=S.Symbol('eps')
        return S.expand(h.subs(d,i*p+delta).subs({g:eps*g for g in [f,q,z,r,m,n,u,delta]})).coeff(eps,1)
    # Seven rows at first order, together with the first variation of B/u
    linearized=[linear(h.coeff(u,0)+u*h.coeff(u,1).subs(T,0)) for h in rs]
    aux=linear(B.coeff(u,1).subs(T,0)+u*B.coeff(u,2).subs(T,0))
    values={f:i*q+u*p*(5*i*x-y)/2,m:0,n:0,r:-7*i*u*p**2/2,
        delta:u*(-3*x*x+5*i*x*y-2*y*y)/4+q*(-x+i*y)/(2*p),z:u*p**2/2}
    assert all(S.expand(h.subs(values))==0 for h in linearized)
    # Prove uniqueness in these six coordinates, uniformly for all non-null positions
    # by a minor with coefficient a power of p times a nonvanishing factor.
    mat=S.Matrix([[h.coeff(j) for j in values] for h in linearized])
    det=mat[[0,1,3,4,5,6],:].det(method='domain-ge')
    assert S.expand(det-8*p**4*(x-i*y)**2)==0
    print('PASS omitting the second derivative of P gives determinant 8 p^4 (x-is)^2')
    assert S.expand(aux.subs(values)-i*p**2*(x-i*y)**2*(16*q+u*p*(27*x+26*i*y)))==0
    print('PASS first-order relation. 16 q = -up (27x+26is)')
    assert S.expand(16*values[r]+u*p*(27*i*p+26*i*p))==-3*i*u*p**2
    print('PASS derivative conflict 56 versus 53, gap 3')
if __name__=='__main__':main()
