"""Algebraicity of the accelerations over L1, without a special base fibre.
Compute the two coefficient layers needed beyond the homogeneous part.
No expanded input, no numerical differentiation, and no projective chart.
"""
from functools import cache
from ordinary import sp,ring,corrected,A
if not __debug__:raise RuntimeError('Run without -O')
R,*names=ring(' '.join([*map(str,A.symbols[:17]),'z','N','s','m','l','eps']),sp.QQ_I)
k,S,a,b,lam=names[:5]
z,N,s,m,l,e=names[-6:]
i=R.ground_new(sp.QQ_I.convert(sp.I))
def inv(v):
    [(powers,c)]=v.items()
    return R.from_dict({tuple(-h for h in powers):1/c})
ik,ia,iz,iN=map(inv,(k,a,z,N))
x=(z+N*iz)/2
y=(z-N*iz)*(-i)/2
U=a*k*S+a*x*ik/4
V=a*(1+y/2)*ik**4-b-a*S*S

# Epsilon is frozen. For each pass replace the current acceleration
# drivers by the two new values from the ordinary pivot equations.
def trunc(poly):
    return R.from_dict({powers:c for powers,c in poly.items() if powers[-1]<3})
def generator(F,J):
    rules=((k,e*U),(S,e*V),(z,m*z),(N,s),(s,F),(m,l),(l,J))
    def derive(p):
        return sum((trunc(p.diff(var)*value) for var,value in rules if value),R.zero)
    return derive

def evaluate(poly,height,F,J):
    D=generator(F,J)
    def orbit(v):
        out=[v]
        for _ in range(height):out.append(D(out[-1]))
        return out+[R.zero]*(5-height)
    entries=names[:17]+orbit(U)+orbit(V)
    @cache
    def scale(j,d):
        v=entries[j]
        if d<0:return inv(v)**(-d)
        if d==1:return v
        return trunc(scale(j,d//2)*scale(j,d-d//2))
    result=R.zero
    for powers,c in poly.items():
        w=sum((j%6)*d for j,d in enumerate(powers[17:]))
        assert w<=height
        if height-w>2:continue
        term=R.ground_new(sp.QQ_I.convert(c))*e**(height-w)
        for j,d in enumerate(powers):
            if d:term=trunc(term*scale(j,d))
        result+=term
    return result
def part(p,h):return p.coeff_wrt(e,h)
def zero(p,*variables):
    indices=[names.index(u) for u in variables]
    return R.from_dict({ex:co for ex,co in p.items() if all(ex[j]==0 for j in indices)})
def form():
    P,H,G=corrected()
    F=-4*k**4*ia*evaluate(P,2,R.zero,R.zero)
    assert not F.diff(l) and not evaluate(P,2,F,R.zero)
    J=-4*i*k**4*ia**2*iN*evaluate(H,3,F,R.zero)
    assert not evaluate(H,3,F,J)
    D=generator(F,J)
    A=4*k**6*N**3*ia*evaluate(G,4,F,J)
    A1=D(A)
    A2=D(A1)
    assert not part(F,0) and part(J,0)==-2*l*s*iN
    assert part(A,0)==-2*l*N**2*(l*N**2+s**2)
    assert not part(A1,0) and not part(A2,0)
    for name,poly,w in [('F',F,2),('J',J,3),('A',A,4),('dA',A1,5),('ddA',A2,6)]:
        assert all(ex[-1]+2*ex[-2]+ex[-3]+ex[-4]==w for ex in poly)
        print(name,'numbers of terms by degree in e',*[len(part(poly,h)) for h in range(3)])
    return A,A1,A2

def check():
    A,A1,A2=form()
    C=part(A1,1)
    B=zero(C,l)
    t=m*N*inv(s)
    rhs=z*(t**2+2*t-5)+64*i*t-8*(6*S*k*k+7*i)+(s*inv(m)*(t**3-6*t*t-t+16)+4*k**6*ia**2)*iz
    assert B==a*m**2*s**2*N**2*ik**2*rhs/4
    assert zero(B,s)==a*m**4*N**4*(N*iz+z)*ik**2/4
    assert zero(part(A2,1),s,l)==a*m**5*N**4*(z-N*iz)*ik**2/4
    t=sp.Symbol('t')
    def op(f,b,n):
        for _ in range(n):f=sp.expand(f.diff(t)+b*f)
        return f
    cols=sp.Matrix([[op(2*t**2+6*t-8,1,n),op(3*t**2-12*t-1,-1,n)] for n in (2,3,4)])
    print('boundary columns',cols)
    f=-6*t**4+6*t**3+299*t*t-248*t-531
    dets=[sp.expand(cols[[0,j],:].det()) for j in (1,2)]
    print('minors',*[sp.cancel(g/h) for g,h in zip(dets,(f,f.diff(t)))])
    assert all(sp.cancel(g/h).is_Rational and g!=0 for g,h in zip(dets,(f,f.diff(t))))
    p=sp.Poly(f,t,modulus=5)
    assert p.degree()==4 and p.gcd(p.diff()).degree()==0
    print('PASS boundary slopes, degree-four minor is squarefree modulo 5')
    def point(p):return zero(p,m,l)
    L=point(part(A,1))*iN**2*inv(s)**2/2
    dM=point(C.diff(m))
    M=-(point(part(A1,2))+L*point(C.diff(l)))*inv(dM)
    assert L==3*a*s*ik**2*iz/8
    assert M==45*N*a*ik**2*iz/128+23*S*a/32+25*a*z*ik**2/128-51*i*a*ik**2/32+3*i*lam/16-11*k**4*ia*iz/32
    assert dM==4*N*N*a*s**3*ik**2*iz
    assert not point(C) and not point(part(A2,1))
    defect=point(part(A2,2))+L*point(part(A2,1).diff(l))+M*point(part(A2,1).diff(m))
    assert defect==dM*(L-s*M.diff(N))==3*N**2*a**2*s**4*ik**4*iz**2/32
    print('L',L.as_expr(),'M',M.as_expr())
    print('defect',defect.as_expr())
    print('PASS both routes to nonzero defect at the last direction')

if __name__=='__main__':check()
