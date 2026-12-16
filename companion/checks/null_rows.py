"""Calculate the four null-coordinate rows from the exact observation."""
from functools import lru_cache
import sympy as sp
from sympy.polys.rings import ring
import null_chart as chart
if not __debug__:raise RuntimeError('enable assertions')

R,g,a,b,L,K,p0,p1,p2,A,d,w,x,E,z,u,*others=ring('g a b L K p0 p1 p2 A d w x E z u m0 m1 m2 f0 f1 f2 f3 n',sp.QQ_I)
one,zero,I=R.one,R.zero,R.from_expr(sp.I)
T=A*d
H=(1+E)**2
def trim(q,degree=0,emax=4):
    return R.from_dict({m:c for m,c in q.items() if m[12]<=emax and min(m[8],m[9])<=degree})
def divT(q):
    assert all(min(m[8],m[9])>0 for m in q)
    return q*chart.power(T,-1)

@lru_cache(None)
def expand_factors(it,ir,iv):
    return (T*z+E)**it*E**ir*(1+T*u-E)**iv

def scaled_row(q):
    """Compute H times a chart row, modulo T^3. The variable g remains a unit."""
    temp=zero
    for m,c in q.items():
        if min(m[7],m[8])>2:continue
        assert not any(m[4:7])
        exp=m[0]-m[1]-2*m[2]-m[3]
        v=(exp,*m[10:17],*m[7:10],0,0,0,0,*m[17:])
        assert len(v)==len(R.gens)
        temp+=R.from_dict({v:c})*expand_factors(m[1],m[2],m[3])
    out=zero
    for m,c in temp.items():
        j=m[0]
        y=R.from_dict({(0,*m[1:]):c})
        for k in range(3-min(m[8],m[9])):
            assert j+2>=k
            out+=y*(1,j,j*(j-1)//2)[k]*(-1-E)**(j+2-k)*(T*(x-z-u))**k
    return out

def speeds(data):
    X,Z,U,VE,VA,Vd,Vw,F=[scaled_row(q) for q in data]
    D={x:divT(X)+H*x,z:divT(Z)+H*z,u:divT(U)+H*u,E:VE,A:VA,d:Vd,w:Vw}
    assert not trim(VA*d+Vd*A+H*T,2,100)
    def initial(q):return q.compose({A:zero,E:zero})
    for k,v in D.items():
        target={z:-x,d:-d}.get(k,zero)
        assert initial(v)==target
    assert all(m[12] for m in VE)
    assert all(m[8] for m in VA)
    print('PASS induced speeds, D(T)=-T, D(z)=-x mod (A,E)')
    assert not (VE-H*E*(1+E-T*u)) or not trim(VE-H*E*(1+E-T*u),2,50)
    return D,divT(F)

def part(q,e):
    return R.from_dict({m[:12]+(0,)+m[13:]:v for m,v in q.items() if m[12]==e})
def canonical(D,F):
    """Fix the coefficients by cancelling the two linear columns."""
    def mod(q,p):return trim(q,p,10**6)
    def step(q,p=1):return mod(chart.deriv(q,D),p)
    F=mod(F,1)
    G=step(F)
    H2=step(G)
    def linear(q):
        row=mod(q,0)
        assert all(m[12] for m in row)
        return row*chart.power(E,-1)
    f,h,y=map(linear,[F,G,H2])
    assert all(q.diff(x).is_ground or (not any(q.diff(v0).diff(v1) for v0 in (x,z) for v1 in (x,z,u))) for q in (f,h,y))
    def det(r,s):return r.diff(x)*s.diff(z)-r.diff(z)*s.diff(x)
    coeff=det(f,h)
    assert coeff==(1-E)*(1+E)**9*(1+4*E)
    # Negative of the determinant with rows (f_x,f_z,F), etc.
    delta=-coeff*H2+det(f,y)*G+det(y,h)*F
    assert not mod(delta,0)
    Q=mod(divT(delta),0)
    J=step(Q,0)
    print('PASS determinant (1-E)(1+E)^9(1+4E) and exact divisibility by T before any E truncation')
    rows=[trim(p) for p in (f,h,Q,J)]
    assert all(not any(m[15:]) for p in rows for m in p)
    print('canonical row sizes',*[len(p) for p in rows])
    return rows

def eliminate(rows):
    f,h,Q,J=rows
    ax,az=f.diff(x),f.diff(z)
    bx,bz=h.diff(x),h.diff(z)
    det=trim(ax*bz-az*bx)
    assert part(det,0)==one
    rev=one
    for _ in range(4):rev=trim(1+rev*(1-det))
    assert trim(rev*det)==one
    sub={x:x-trim(rev*trim(bz*f-az*h)),z:z-trim(rev*trim(ax*h-bx*f))}
    assert all(not v.diff(x) and not v.diff(z) for v in sub.values())
    def reduce(q):
        c=trim(q.compose(sub))
        assert not c.diff(x) and not c.diff(z) and c.degree(u)<=2
        return c
    assert not reduce(f) and not reduce(h)
    q,j=reduce(Q),reduce(J)
    r=trim((q.diff(u).diff(u)*j-j.diff(u).diff(u)*q)/2)
    assert r.degree(u)<=1
    return q,r

if __name__=='__main__':
    coeffs=canonical(*speeds(chart.chart(chart.position())))
    print('reduced pair sizes',*map(len,eliminate(coeffs)))
