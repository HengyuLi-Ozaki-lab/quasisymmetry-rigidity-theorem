"""Exact algebra behind the paper arguments. No numerical integration."""
import sympy as sp
from sympy import symbols, Rational as Q

def zero(expr):
    val=sp.cancel(expr)
    if val!=0:raise ArithmeticError(val)

def phase():
    c,s,t,U,V,Y,P,mu,al,ell,C=symbols('c s theta U V Y P mu alpha ell C')
    G=s-2*c
    eta=1+G/(2*s)
    up=(V-mu)/s+2*Y
    yp=-2*c*U+eta*P+t
    rel=(P+G*U)*V-(G*P+2*s*t)*Y-mu*(P-2*c*U)
    zero(rel-s*(U*V+(P-2*c*U)*up-2*Y*yp))
    zero(rel/U-(G*V+(P/U)*(V-mu)+2*c*mu-Y/U*(G*P+2*s*t)))
    # z=1/k; p=P/k, v=V/k. Multiply the difference of the squares by z^2.
    # The O(1) assertion becomes divisibility by z^2, modulo the two laws.
    z,p,v,a,r=symbols('z p v a r')
    sq=(G*v+z*p*(v-z*mu)+2*c*mu*z)**2-(-c+p*z-a**2*z**4)*(G*p+2*s*t*z)**2
    goal=G*(v*v+c*p*p)-s*(al-4*c*t)*p*z+4*c*mu*v*z
    diff=sp.expand(sq-G*goal)
    zero(diff.coeff(z,0))
    zero(diff.coeff(z,1)-G*p*(2*(v*v+c*al)-G*(p*p-al)))
    # Substitute v^2+c*al = ell*p*z + C*z^2 and p^2-al=r*z.
    zero((2*(ell*p*z+C*z*z)-G*r*z).subs(z,0))
    # s=2c and mu=0: derivative of the replacement quadratic.
    zero((2*P*V-2*s*t*up+2*t*V-2*(P*V-2*s*t*Y)).subs(mu,0))
    print("8.1 joint identity, two leading orders after squaring, singular derivative: PASS")

def special():
    c,t,h,k,P,Y=symbols("c theta h k P Y")
    U=k*k
    up=2*Y+h
    kp=up/(2*k)
    yp=-2*c*U+Q(3,2)*P+t
    V=(2*Y*yp-(P-2*c*U)*up)/U
    S=2*U*(P+2*t)+h*(2*Y+h)
    Sp=2*up*(P+2*t)+2*U*V+2*h*yp
    zero(k*Sp-3*S*kp+6*h*k*kp**2)
    print("8.1 constant-defect periodic identity: PASS")

def example():
    x,v=symbols("x v")
    P=x+Q(5,2)
    U=x*x+Q(3,2)*x+Q(7,8)
    Y=(x+1)*v
    def D(f):return sp.diff(f,x)*v-sp.diff(f,v)*x
    def unit(f):zero(sp.rem(sp.expand(f),v**2+x**2-1,v))
    unit(U-(x+Q(3,4))**2-Q(5,16))
    unit(Y*Y-U*P+U*U+Q(27,64))
    unit(D(Y)+2*U-2*P+Q(9,4))
    unit(D(P)+2*(D(U)-2*Y))
    unit(D(P)**2+U-Q(3,2)*P+Q(15,8))
    unit(D(P)**2+P**2-5*P+Q(21,4))
    print("8.1 periodic scalar example: positivity, conic, mass, speed and both energies PASS")

if __name__=='__main__':
    print("SymPy",sp.__version__)
    phase()
    special()
    example()
