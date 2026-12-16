"""Unit-speed chart away from 1+s^2=0. Compute from the position recurrence.
All operands are exact. No eliminated forms or work files are read.
"""
from itertools import combinations
from radial_chart import (sp, prepare, make, jets, motion, red, indices, pivots,
    XX, YY, x, s, d, p, q, f, z, r, E, a, c, W, lam, beta, nu)
if not __debug__:raise RuntimeError('Run without -O')
u,e0,L,D,Y=sp.symbols('u e L D Y')
Q=sp.Rational

def moving(tab):
    rows=jets([t[0,0] for t in tab])
    # The new time scale in the second valuation.
    for t,weight in zip(rows, [2,3,4,5,6,3,4,5,6,4,5,6,7]):
        euler=E*t.diff(E)+sum(i*y*t.diff(y) for vs in (XX,YY) for i,y in enumerate(vs))
        assert sp.expand(euler-weight*t)==0
    for t in tab:assert set(i for i,j in t if j==1)=={1,2}
    vals=[x];side=[s]
    for _ in range(6):
        vals.append(motion(vals[-1]))
        side.append(sp.expand(motion(side[-1])-x*side[-1]))
    point=dict(zip(XX+YY,vals+side))|{E:sp.S.One}
    at={g:red(t.xreplace({x:1,s:0})) for g,t in point.items()}
    vel=s*(s-nu)
    def dot(t):return ((nu-s)*(1+s**2)*t.diff(s)-nu*vel*t.diff(nu)+
            (1-vel)*beta*t.diff(beta))
    assert sp.cancel(dot(beta*(nu-s)/nu**2))==0
    assert sp.expand(dot(2*nu**2-s**2-1)+2*vel*(2*nu**2-s**2-1))==0
    for vs,b in ((vals,0),(side,1)):
        for i,t in enumerate(vs[:-1]):
            assert sp.expand(dot(t.subs(x,1))-vs[i+1].subs(x,1)-
                (b-(i+1)*vel)*t.subs(x,1))==0
    J=sp.Matrix(rows).jacobian(XX[1:]+YY[2:]).xreplace(at)
    cofs=[0]*9+[1,-Q(7,4),Q(5,4),Q(89,8)]
    corr=jets([t[2,1] for t in tab],True)
    mat=J.row_join(sp.Matrix(cofs)).row_join(sp.Matrix(corr).xreplace(at))
    mat[:,6:11]*=nu;mat[5:9,:]*=nu
    mat=mat.applyfunc(red)
    tri=mat[indices,pivots]
    free=[0,6,11,12]
    test=8*(mat[9:,free]-mat[9:,pivots]*tri.inv()*mat[indices,free])
    assert test[:,3]==a**2*sp.Matrix([9,-35,Q(233,2),-Q(609,2)])
    assert test.det()==0
    print('PASS homogeneity in the second valuation and the moving solution, through index six.')
    print('PASS additional bidegree (2,1) column',test[:,3].T,'determinant',test.det())

def classify(tab):
    vals={E:1,x:1,p:s*(d-1),q:s*(f-3*d+1),r:s*(z-4*f-3*d**2+6*d-1)}
    P,H,G=[sp.factor(t[0,0].xreplace(vals)) for t in tab]
    assert H==0 and sp.expand(P-(s**2+1)*(d*d-d+f))==0
    G=G.xreplace({f:d-d*d,z:(1-2*d)*(d-3*d*d)+3*d*(d-d*d)})
    R=16*d**4-2*d**3+16*d**2*s**2-7*d*s**2+11*d+2*s**2-2
    assert sp.expand(4*G-(s**2+1)*R)==0
    assert R.subs(d,0)==2*(s**2-1)
    assert sp.expand(81*R.subs(d,Q(1,3))-117*s**2-145)==0
    print('PASS fixed s. With 1+s^2 nonzero, d=0 or 1/3 and s^2=1 or -145/117.')

def lift(dd,ss,de,cut):
    # The true derivative varies both scales. Only the first three pairs
    # enter a row before differentiation.
    ent={x:sp.S.One,s:ss,E:sp.S.One,d:dd}
    for seq,offset in ((XX,0),(YY,1)):
        for i in range(1-offset,3):
            v=ent[seq[i]]
            ent[seq[i+1]]=cut(de(v)+((i+1)*dd-offset)*v)
    return ent

def linear(tab,dd,ss):
    ent=lift(dd+u*D,ss+u*Y,lambda t:L*u*t.diff(u),sp.expand)
    def ev(t):return sp.expand(t.xreplace(ent))
    assert all(ev(t[0,0]).coeff(u,0)==0 for t in tab)
    mat=sp.Matrix([ev(t[0,0]).coeff(u,1) for t in tab]).jacobian([D,Y])
    w1=sp.Matrix([ev(t[1,1]).coeff(u,0) for t in tab])
    w2=sp.Matrix([ev(t[2,1]).coeff(u,0) for t in tab])
    return mat.applyfunc(sp.factor),w1.applyfunc(sp.factor),w2.applyfunc(sp.factor)

def regular(tab):
    for sign in (1,-1):
        rho=sign*sp.sqrt(-Q(145,117))
        M,v1,v2=linear(tab,Q(1,3),rho)
        ell=M[:,0].cross(M[:,1]).applyfunc(sp.factor)
        assert sp.gcd_list(list(ell))==1
        t1=sp.factor(ell.subs(L,-Q(1,3)).dot(v1))
        t2=sp.factor(ell.subs(L,Q(1,3)).dot(v2))
        assert t1==-Q(1207360,43243551)*W*a and t2==Q(885920,43243551)*a**2
        print('PASS d=1/3 sign', sign,'cross product',ell.T,'gcd 1, evaluated',t1,t2)

def resonant(tab,ss):
    M,v1,v2=linear(tab,0,ss)
    M[1,:]*=ss;M[:,1]*=ss
    v1[1]*=ss;v2[1]*=ss
    A=a*(-9*W+2*a*beta+4*ss*lam)/4
    B=a*(W-2*a*beta)/4
    for power,v in enumerate((v1,v2)):
        y=sp.Matrix([sp.expand(t).coeff(beta,power) for t in (B,A)])
        assert (M.subs(L,power)*y+v).applyfunc(sp.expand)==sp.zeros(3,1)
    ell=M[:,0].cross(M[:,1])
    assert sp.Poly(sp.gcd_list(list(ell)),L).monic().as_expr()==L+1
    M[:,1]=((M[:,1]+M[:,0]/2)/(L+1)).applyfunc(sp.cancel)
    assert M.applyfunc(sp.expand)==sp.Matrix([[2*(L-1),L-1],[0,-L**2],
      [(28*L**2-37*L+21)/6,7*L**2/3-85*L/12+Q(15,4)]]).applyfunc(sp.expand)
    ell=M[:,0].cross(M[:,1]).applyfunc(sp.factor)
    assert sp.gcd_list(list(ell))==1
    print('PASS d=0, s=',ss,'first order, removing L+1 gives',ell.T,'gcd 1')
    # Compute modulo (u^2, u e^2, e^3), where u is the freely varying
    # parameter on the moving solution. Pure u powers cancel separately.
    dd=u/2+e0*B
    s0=ss*(1+u+e0*A)
    def trim(t):
        g=sp.expand(t)
        return sum(u**i*e0**j*g.coeff(u,i).coeff(e0,j)
                   for i,j in ((0,0),(1,0),(0,1),(1,1),(0,2)))
    def deriv(t):
        return (-u*t.diff(u)-t.diff(e0)*dd*e0+t.diff(beta)*beta*(1-dd)+
            t.diff(W)*a*e0*(ss/beta-c-W**2))
    ent=lift(dd,s0,deriv,trim)
    rows=[]
    for row in tab:
        t=trim(sum(beta**(i-j)*e0**j*t.xreplace(ent)
                      for (i,j),t in row.items() if j<=2))
        assert t.coeff(e0,0)==t.coeff(u,0).coeff(e0,1)==0
        rows.append(t)
    rows[1]*=ss
    for ie in (1,2):
        vec=sp.Matrix([sp.expand(t).coeff(u,2-ie).coeff(e0,ie) for t in rows])
        print('vector e^%d u^%d'%(ie,2-ie),vec.applyfunc(sp.factor).T)
        expected=3*W*a if ie==1 else 12*ss*a**2/beta-a**2*(7*W**2+4*c)/2
        ans=0
        for t in vec:assert sp.Poly(sp.cancel(t*beta),beta).degree()<=3
        for j in range(-1,3):
            ans+=beta**j*ell.subs(L,j-(2-ie)).dot(vec.applyfunc(lambda t:sp.expand(t).coeff(beta,j)))
        assert sp.expand(ans-expected)==0
        print('PASS projected coefficient',sp.expand(ans))

def main():
    tab=make(prepare())
    moving(tab)
    classify(tab)
    regular(tab)
    for ss in (1,-1):resonant(tab,ss)
    print('PASS unit speed, non-null position. All computations start from position coefficients.')
if __name__=='__main__':main()
