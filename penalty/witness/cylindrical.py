"""Route B. Cylindrical strain, flux area and angle quadratures, no project imports.
Reflection-symmetric positive Hessian inputs only. Python 3 + SymPy + NumPy.
"""
import numpy as np
import sympy as s

DATA={
    'ITER01': '2.31744 0 1.36096 .367236 0 -3.87618 0 -.518292 62.5043 1.9346',
    '10MA': '1.62025238 0 .951473691 .257419106 0 -3.4748911 0 -.362359891 67.6093681 2.77188258'
}
CASES=[('ITER01',n) for n in range(2,7)]+[('10MA',3)]
def params(text):
    h,k,a,c30,c21,c40,c31,q,l1,q1=map(s.Rational,text.split())
    if min(h,a)<=0 or k or c21 or c31: raise ValueError('need upright reflection chart, positive Hessian')
    l=-h-a-q
    c12=(h-6*c30-2*q)/2
    c22=(3*c30-h-12*c40-l*h*h-(l1+q1)*h/2-q)/2
    c04=(c12-2*c22-l*a*a-(l1+q1)*a/2)/12
    return h,a,c30,c12,c40,c22,c04,l,q,q1

def disk(text,npoints=64):
    """Taylor coefficients over outboard clockwise Boozer alpha, no finite r fits."""
    h,a,C,D,E,F,G,l,q,q1=map(float,params(text))
    o=np.sqrt(a*h)
    e=(a/h)**0.25
    theta=2*np.pi*np.arange(npoints)/npoints
    X=e*np.cos(theta)
    Y=-np.sin(theta)/e
    k=np.fft.fftfreq(npoints,1/npoints)
    def diff(u): return np.fft.ifft(1j*k*np.fft.fft(u)).real
    def integral(u):
        assert abs(u.mean())<1e-10*(1+np.max(abs(u)))
        c=np.fft.fft(u)
        c[0]=0
        c[1:]/=1j*k[1:]
        v=np.fft.ifft(c).real
        return v-v[0]
    b=-(C*X**3+D*X*Y**2)/o
    c=2.5*b*b-(E*X**4+F*X**2*Y**2+G*Y**4)/o
    d1=3*b-X
    d2=4*c+2*b*b-4*b*X+X**2
    shift=-(d2.mean()+l*o/2)/4
    # Covariant poloidal component at constant geometric toroidal angle.
    bx=h*X
    by=a*Y
    beta2=by*diff(X)-bx*diff(Y)
    beta3=(by*b+2*D*X*Y)*diff(X)-(bx*b+3*C*X**2+D*Y**2)*diff(Y)
    beta3+=by*diff(X*b)-bx*diff(Y*b)-X*beta2
    v2=integral(beta2-beta2.mean())
    v3=integral(beta3-beta3.mean()-beta2.mean()*d1)
    a1=integral(d1)
    a2=integral(d2-d2.mean())+o*v2
    def invert(g):
        return np.array([g*0,g,g*b-a1*diff(g),
            g*(c+shift)-a1*diff(g*b)+(d1*a1-a2)*diff(g)-.5*a1*a1*g])
    x,y=invert(X),invert(Y)
    phi=np.array([0*X,0*X,-v2,-v3+a1*diff(v2)])
    return x,y,phi,o,-o*d2.mean()

def mons(d):
    return [(i,k-i) for k in range(d+1) for i in range(k+1)]

def cylinder(text,n):
    """Exact equations for the five fields. Build operators on monomials in Q(i)."""
    h,a,C,D,E,F,G,l,q,q1=params(text)
    x,y=s.symbols('x y')
    R=1+x
    W=(h*x*x+a*y*y)/2+C*x**3+D*x*y*y+E*x**4+F*x*x*y*y+G*y**4
    m=(W.diff(y),1,-W.diff(x))
    w=s.I*n
    # Rows are divergence, strain contracted against m, and pressure transport.
    # Each tuple is (variable index, x derivative, y derivative, multiplier).
    operators=[
        [(0,1,0,R),(0,0,0,1),(1,0,0,w),(2,0,1,R),(4,0,0,2*R)],
        [(0,1,0,2*R*m[0]),(1,1,0,R),(0,0,0,w),(1,0,0,-1),
         (0,0,1,R*m[2]),(2,1,0,R*m[2]),(4,0,0,2*R*m[0]),(3,0,0,R**2*m[2])],
        [(0,0,1,R*m[0]),(2,1,0,R*m[0]),(1,0,1,R),(2,0,0,w),
         (2,0,1,2*R*m[2]),(4,0,0,2*R*m[2]),(3,0,0,-R**2*m[0])],
        [(1,1,0,R*m[0]),(0,0,0,w*m[0]+2),(1,0,0,-m[0]+2*w),
         (1,0,1,R*m[2]),(2,0,0,w*m[2]),(4,0,0,2*R)],
        [(3,0,0,w),(3,1,0,R*m[0]),(3,0,1,R*m[2]),(4,0,0,2*R**2*(q+q1*W))]]
    var=[(f,i,j) for f in range(5) for i,j in mons(4 if f<3 else 3)]
    axis=[(0,0,0),(2,0,0)]
    var=[v for v in var if v not in axis]+axis
    rows=[(r,i,j) for r in range(5) for i,j in mons(4 if r==3 else 3)]
    idx={r:i for i,r in enumerate(rows)}
    A=s.zeros(len(rows),len(var))
    for r,terms in enumerate(operators):
        for f,dx,dy,mul in terms:
            for (p,t),val in s.Poly(mul,x,y).terms():
                for col,(field,i,j) in enumerate(var):
                    if f!=field or i<dx or j<dy: continue
                    row=idx.get((r,i+p-dx,j+t-dy))
                    if row is not None:
                        A[row,col]+=val*(i if dx else j if dy else 1)
    return A,var

def lift(text,n):
    """Numerical map of exact null vectors. Use oblique coordinates only after rank check."""
    if not isinstance(n,int) or n<2: raise ValueError('positive integer n >= 2 required')
    A,var=cylinder(text,n)
    red,piv=A.to_DM().rref()
    hidden=sum(j<53 for j in piv)
    relations=len(piv)-hidden
    if hidden!=52 or relations!=3 or max(piv)>=63:
        raise ValueError(f'exceptional stratum: hidden={hidden}, projected={relations}, pivots={piv}')
    free=[j for j in range(53,65) if j not in piv]
    # The omitted hidden free column is z=x^4, outside the observed orders.
    assert [var[k] for k in range(53) if k not in piv]==[(2,4,0)]
    U=s.zeros(65,len(free))
    for j,k in enumerate(free): U[k,j]=1
    M=-red.to_Matrix().extract(range(len(piv)),free)
    for j,k in enumerate(piv): U[k,:]=M[j,:]
    assert A*U==s.zeros(55,9)
    return np.array(U.tolist(),complex),var

def model(text,n,npoints=64,remove_phase=False):
    x,y,phi,o,i2=disk(text,npoints)
    h,a,C,D,E,F,G,l,_,_=map(float,params(text))
    if any(s.Rational(n*n)==j*j*params(text)[0]*params(text)[1] for j in range(1,4)):
        raise ValueError('pressure resonance through degree three: use full rank and horizon analysis')
    U,var=lift(text,n)
    one=np.zeros_like(x); one[0]=1
    def mul(u,v):
        return np.array([sum(u[k]*v[j-k] for k in range(j+1)) for j in range(4)])
    sqx,sqy=mul(x,x),mul(y,y)
    wx=h*x+3*C*sqx+D*sqy
    wy=a*y+2*D*mul(x,y)
    field=mul(one-x+sqx-mul(sqx,x),one+l*((h*sqx+a*sqy)/2+C*mul(x,sqx)+D*mul(x,sqy))
                +.5*(mul(wx,wx)+mul(wy,wy)))
    w=1j*n
    phase=one if remove_phase else one+w*phi
    polys={(0,0):one}
    for i,j in mons(3)[1:]:
        polys[i,j]=mul(x,polys[i-1,j]) if i else mul(y,polys[i,j-1])
    T=mul(one+x,phi)
    alpha=np.arange(npoints)*2*np.pi/npoints
    output=[]
    for col in U.T:
        u,f,z,t,v=[sum((k*polys[i,j] for k,(b,i,j) in zip(col,var)
                         if b==b0 and i+j<4),0*one) for b0 in range(5)]
        strength=mul(mul(field,v),phase)
        rows=[]
        for j in range(4):
            for m in range(j%2,j+1,2):
                if m:
                    rows.extend([2*np.mean(strength[j]*np.cos(m*alpha)),
                                2j*np.mean(strength[j]*np.sin(m*alpha))])
                else: rows.append(strength[j].mean())
        rho,Z=col[-2:]
        f0=f[0,0]
        assert abs(w*f0+rho+v[0,0])<1e-9
        # Position in the perturbed Frenet frame, at fixed Boozer angles.
        X=rho*one+w*w*Z*y+(w*rho-f0)*T-mul(phase,u-mul(f,phi))
        Y=mul(phase,z)-Z*one+w*w*Z*x-w*Z*T
        shape=[(-1.)**m*np.mean(P[j]*np.exp(-1j*m*alpha))
                  for P in (X,-1j*Y) for j in range(1,4) for m in range(-j,j+1,2)]
        output.append(rows+shape+[rho,1j*Z])
    raw=np.array(output).T
    select=raw[[0,1,2,4,5,8,9,28,29]]
    B=np.linalg.solve(select.T,raw.T).T
    if np.max(abs(B.imag))>1e-7 or np.linalg.cond(select)>1e11:
        raise ValueError('ill-conditioned strength parametrization or broken reflection')
    return B.real[:10],B.real[10:28]

if __name__=='__main__':
    for name,n in CASES:
        B,S=model(DATA[name],n)
        print(name,n,'o, iota2',disk(DATA[name])[3:],'shape sv',np.linalg.svd(S[:,:7],compute_uv=False),
              'max |y|,|shape|',np.max(abs(B)),np.max(abs(S)))
