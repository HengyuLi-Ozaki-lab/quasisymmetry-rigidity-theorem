"""Two simple roots and their first incompatible coefficients. No table input."""
from null_rows import (sp,R,one,zero,I,a,b,L,K,p0,p1,p2,A,d,w,E,u,trim,part,
                       chart,eliminate,canonical,speeds)
if not __debug__:raise RuntimeError('enable assertions')

def profile(q,r):
    v=a*(w+I*(3*L-K))
    assert part(q,0).compose(A,zero)==8*u*(u-v)
    assert r.degree(u)==1 and not part(r,0)
    assert all(not part(r,j).compose(A,zero) for j in range(3))
    for phi in (0,1):
        c0=a*b*(b*L+2*p0-9)-4*b**2*p2
        c1=I*(1+2*phi)*(3*L-K)-6*b*p1
        c2=a*(b*L-4*p0+4+2*phi)+2*b*p2
        c=part(r,3).compose({A:zero,u:phi*v})
        assert c==-384*a*(a*c0+a*c1*w+c2*w**2)
        assert not any(restrict(t,phi) for t in (c0,c1,c2))
    print('PASS the two roots, profile quadratic and two real specializations')

def restrict(v,phi):
    h={K:3*L,p0:b*L/2+(4*phi-1)*one/6,p1:zero,
       p2:a*L/2-(7-phi)*a*chart.power(b,-1)/3}
    t=v.compose(h)
    assert all(min(e)>=0 for e in t)
    return t

def value(f,v):return trim(f.compose(u,v))
def face(f):return f.compose(A,zero)

def final(q,r,phi):
    B=a*w
    q,r=restrict(q,phi),restrict(r,phi)
    # The abscissa u is a free polynomial variable until the very last step.
    assert face(part(q,0))==8*u*(u-B)
    assert face(part(r,3))==-768*B*(u-phi*B)
    assert part(face(q),1).compose(u,phi*B)==-8*(2*phi-1)*B*(B+(1+3*phi*one/2)*a**2*d)
    assert part(face(r),4).compose(u,phi*B)==-48*a*((17+3*phi)*a**2*d*w-16*a*w**2)
    # Lift the nonzero root on d=0. Only the first correction is needed on A=0.
    if phi==1:
        horiz=a*((1+E)*w+I*a*A*(1+3*E+6*E**2)-A*L**2*(1+E)**2*(w-I*a*A))
        qh=q.compose(d,zero)
        rh=r.compose(d,zero)
        assert part(qh,0)==8*u*(u-part(horiz,0))
        assert not value(qh,horiz) and not value(rh,horiz)
        for j in range(1,5):
            low=sum((part(horiz,i)*E**i for i in range(j)),zero)
            assert part(value(qh,low),j)==-8*part(horiz,0)*part(horiz,j)
        v=horiz+5*a*a*d*E/2
    else:
        v=(B+a**2*d)*E
        assert part(r,1).diff(A).compose({A:zero,u:zero})==-64*I*a**3*w
    assert face(v)==phi*B+E*(B+(1+3*phi*one/2)*a*a*d)
    assert not part(face(value(q,v)),1)
    r4=-(1584 if phi==0 else 2880)*a**3*d*w
    assert face(value(r,v))==E**4*r4
    # Divided difference, polynomial even at u=v. No localization.
    dq=q.diff(u)+(v-u)*q.diff(u).diff(u)/2
    dr=r.diff(u)
    test=trim((dq*r-dr*q)/8)
    assert test==trim((dq*value(r,v)-dr*value(q,v))/8)
    assert face(test).compose(u,phi*B)==(2*phi-1)*B*E**4*r4
    if phi:
        assert not test.compose(d,zero)
    else:
        assert not part(test,0)
        assert part(test,1).diff(A).compose({A:zero,u:zero})==64*I*a**4*w**2
    print('PASS centre',phi,'vertical lift, E^5 d coefficient / (a^4 w^2)',[1584,-2880][phi],
          'mixed AE^2 coefficient / (i a^4 w^2)',[64,0][phi])

def main(q,r):
    profile(q,r)
    for phi in (0,1):final(q,r,phi)
    print('PASS both centres from the position equations with no stored polynomials')
if __name__=='__main__':
    print('SymPy',sp.__version__)
    main(*eliminate(canonical(*speeds(chart.chart(chart.position())))))
