"""Verify all the pole rows from the ordinary position calculation. No input table.
Coordinates in the second ring are k, a, c=ab, w=W, s=ab+W²+DW, the
parameters, X= Dk/k, Y=D log(k²s) and their successive derivatives.
A coefficient with index (i,j) gains a factor k^i and derivative weight j.
"""
from collections import Counter
from ordinary import sp, ring, A, D, k, a, ks, ia, ik, ss
from poleforms import prepare, grade, X, X2, Z, W
if not __debug__:raise RuntimeError("Run without -O")
from functools import cache
ringA,*g0=ring('k a c w s lam K P0 P1 P2 m0 m1 m2 f0 f1 f2 f3 n2 X d f g u4 u5 Y e h i v4 v5',sp.QQ)
ko,aa,cc,w,s=g0[:5]
x,d,f,g3=g0[18:22]
y,e,hh,h3=g0[24:28]
def inv(z):return ringA.from_dict({tuple(-n for n in z.LM):sp.QQ.one})
DY=[(ko,ko*x),(w,s-cc-w*w),(s,s*(y-2*x))]+list(zip(g0[18:23],g0[19:24]))+list(zip(g0[24:29],g0[25:30]))
def diff(p):return sum((p.diff(z)*r for z,r in DY),ringA.zero)
def seq(t,n):
    out=[t]
    for _ in range(n):out.append(diff(out[-1]))
    return out
v=[ko,w*inv(aa),aa,cc*inv(aa),*g0[5:18],*seq(ko,6)[1:],*seq(w*inv(aa),6)[1:]]
assert len(v)==29
@cache
def pp(i,n):
    if n<0:return inv(v[i])**(-n)
    return v[i]**n
def trans(z):
    result=ringA.zero
    for m,t in z.items():
        r=ringA.ground_new(t)
        for i,n in enumerate(m):
            if n:r=r*pp(i,n)
        result+=r
    return result
def gr(m):
    return m[0],sum((i%6+1)*n for i,n in enumerate(m[18:]))
def part2(p,i,j=None):
    return ringA.from_dict({m:t for m,t in p.items() if m[0]==i and (j is None or gr(m)[1]==j)})*(inv(ko)**i if i>=0 else ko**(-i))
def support(row,degree):
    return {i:max(b for q,b in map(degree,row) if q==i) for i in sorted({degree(m)[0] for m in row},reverse=True)}

def test_speed(p,h,g):
    # leading terms before introducing Y, which is not needed at a velocity pole
    def top(row,j):
        return A.from_dict({m:t for m,t in row.items() if grade(m)[1]==j})
    u=ks[3]*ik
    z=ks[4]*ik
    assert top(p,4)==16*a**2*(u*X+X2**2-7*X2*X**2+5*X**4)
    assert top(D(p),5)==16*a**2*(X*z+3*u*X2-9*u*X**2-16*X*X2**2+41*X2*X**3-20*X**5)
    assert top(g,6)==32*a**4*ik**2*(3*X2*z+3*u**2+11*X**2*z-24*X*X2*u-24*X2**3-75*X**3*u+40*X**2*X2**2+292*X**4*X2-250*X**6)/3
    for name,q,b,cost in [('P',p,4,2),('DP',D(p),5,3),('G',g,6,4)]:
        assert max(grade(m)[1] for m in q)==b
        assert max(sum(j*n for j,n in enumerate(m[17:23]))+sum(max(0,j-1)*n for j,n in enumerate(m[23:])) for m in q)==cost
        print(name,'top terms',len(top(q,b)),'weight bounds',b,cost)
    e0,r=sp.symbols("E r")
    i=-r**2+7*r*e0-5*e0**2
    q=-3*i*r+9*e0*i+16*e0*r**2-41*e0**2*r+20*e0**3
    V=3*r*q+3*i**2+11*e0*q-24*e0*r*i-24*e0*r**3-75*e0**2*i+40*e0**2*r**2+292*e0**3*r-250*e0**4
    assert sp.expand(V/3)==4*r**4-17*e0*r**3+27*e0**2*r**2+3*e0**3*r-25*e0**4
    print('PASS the same quartic at a velocity pole and at the fast curvature pole')

def test_stationary(p,h):
    V=k**2*Z
    j,q,r=D(V),D(D(V)),D(D(D(V)))
    d,f,g=D(X),D(D(X)),D(D(D(X)))
    pp=4*(j**2-2*j*V*X+q*V)+16*a**2*(d**2-2*d*X**2+f*X)
    hp=8*a**2*(-2*j*d*X+j*f-q*d-2*q*X**2-r*X+2*V*d**2+2*V*f*X+V*g)
    ps=4*k**2*a**2*d+W*(10*j*V+2*V**2*X+72*a**2*d*X-16*a**2*f+8*a**2*X**3)
    hs=k**2*a**2*(4*j*X-2*q+8*V*d+16*V*X**2)+W*(13*j*V**2+16*j*a**2*d+28*j*a**2*X**2+
        52*q*a**2*X+8*r*a**2+24*V*a**2*d*X-36*V*a**2*f)
    for row,i in [(p-pp-ps,6),(h-hp-hs,8)]:
        assert all(a0+2*b0<i for a0,b0 in map(grade,row))
    aa,b0,C,w0,z,rho=sp.symbols('a b C w z rho')
    def reduce(expr):return sp.expand(sp.rem(sp.expand(expr),C**2+4*aa**2,C))
    t=sp.Symbol('t')
    # normalized jets of X equal (1,2,8,48). V=C X + F.
    j,q,r=2*C+t*rho,8*C+t*rho*(rho+2),48*C+t*rho*(rho+2)*(rho+4)
    V=C+t
    d,f,g=2,8,48
    pp=4*(j**2-2*j*V+q*V)+16*aa**2*(d**2-2*d+f)
    hp=8*aa**2*(-2*j*d+j*f-q*d-2*q-r+2*V*d**2+2*V*f+V*g)
    assert reduce(pp).coeff(t,0)==reduce(hp).coeff(t,0)==0
    assert sp.factor(reduce(pp).coeff(t,1)-4*C*(rho+2)**2)==0
    assert reduce(hp).coeff(t,1).subs(rho,0)==576*aa**2
    j,q,r,V=2*C,8*C,48*C,C
    ps=4*b0*aa**2*d+w0*(10*j*V+2*V**2+72*aa**2*d-16*aa**2*f+8*aa**2)
    hs=b0*aa**2*(4*j-2*q+8*V*d+16*V)+w0*(13*j*V**2+16*j*aa**2*d+28*j*aa**2+
          52*q*aa**2+8*r*aa**2+24*V*aa**2*d-36*V*aa**2*f)
    assert reduce(ps)==8*b0*aa**2-64*aa**2*w0
    assert reduce(hs)==24*C*b0*aa**2+576*C*aa**2*w0
    assert reduce(9*C*(16*C*z+ps)+576*aa**2*z+hs)==96*C*b0*aa**2
    print('PASS stationary case, both weights and the two possible orders of F')

def main(data=None):
    raw=prepare(data)
    assert list(map(len,raw))==[107,316,1154]
    test_speed(*raw)
    test_stationary(*raw[:2])
    P,H,G=map(trans,raw)
    assert list(map(len,[P,H,G]))==[74,223,782]
    for n,r,row in zip('PHG',raw,[P,H,G]):
        actual=support(row,gr)
        assert actual==support(r,grade)
        print(n,len(r),'to',len(row),'maximal orders by k exponent',actual)
    assert part2(P,4)==s**2*(cc+3*s-2*w**2+2*w*x+10*w*y+4*(e-2*x*y+2*y**2))
    assert part2(P,0,4)==16*aa**2*(d**2-2*x**2*d+x*f)
    assert part2(H,6)==s**3*(-cc+5*s-5*w**2+13*w*y)
    assert part2(H,4,2)==2*aa**2*s*(8*x**2+2*x*y-y**2+4*d-e)
    h24=-2*x**2*y**2-2*x**2*e-x*y**3-2*x*y*d-3*x*y*e+2*x*f-x*hh-y**2*d+y*f+2*d**2-d*e+g3
    assert part2(H,2,4)==8*aa**2*s*h24
    assert part2(G,6)==s**4*((-10*cc+8*s-17*w**2)/2-w*(22*x-37*y)+4*(4*x**2-6*x*y+8*y**2-d))
    g24=(30*x**3*y-128*x**2*y**2+12*x**2*d-85*x**2*e+59*x*y**3+62*x*y*d+
        87*x*y*e+48*x*f+14*x*hh+6*y**4-33*y**2*d+15*y**2*e-21*y*f+3*y*hh+12*d**2-18*d*e+3*e**2)
    assert part2(G,2,4)==8*aa**2*s**2*g24/3
    print('PASS top k layers and the mixed layers H42, H24 and G24')
    # In the lower-bound test give X_j weight (2,j) for j=0,1,...
    # and Y_j weight (0,j+1). Check every leftover monomial.
    for row,main,di,dj in [(P,[(4,2)],4,2),(G,[(6,2),(2,4)],2,4)]:
        for m in row:
            if gr(m) in main:continue
            i,j=gr(m)
            n=sum(m[18:24])
            assert j-n<=dj and i+2*j<=di+2*dj and (n or i+2*j<di+2*dj)
    print('PASS bounds at tX=0 in residue')
    # Slow derivative, and the case tX small.
    X0,Y0,d0,f0,g4,e0,h0=map(sp.Symbol,['X','Y','d','f','g','e','h'])
    assert h24.as_expr().subs({X0:1,Y0:0,d0:4,f0:32,g4:384,e0:0,h0:0})==480
    assert g24.as_expr().subs({X0:0,Y0:1,d0:0,f0:0,e0:-2,h0:8})==12
    # Test the rational identity for the regular derivative at c=-w², s=0.
    Al=sp.Rational
    y0=Al(4,13)
    x0=(3-10*y0-8*y0**2)/(2-8*y0)
    assert x0==Al(47,26)
    assert -Al(7,2)-22*x0+37*y0+4*(4*x0**2-6*x0*y0+8*y0**2)==Al(3407,338)
    print('PASS residual regular value 3407/338; slow H24 480; G24 12')
if __name__=='__main__':main()
