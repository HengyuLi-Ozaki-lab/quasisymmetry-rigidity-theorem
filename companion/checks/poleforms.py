"""Three consequences of the position equations adapted to a curvature pole."""
from ordinary import k,S,a,b,lam,K,ia,ik,ks,ss,D,P1,P2,A,rows
W=a*S
c=a*b
X=ks[1]*ik
X2=ks[2]*ik
Z=c+W**2+a*ss[1]
J=Z*k**2
T=D(Z)+2*X*Z
def prepare(data=None,*,isotropic=False):
    R,Y3,X3=rows() if data is None else data
    H=Y3-k**2*D(D(R))/6+W*k**2*D(R)/6
    C=(4*S**2*a*k**4-2*a+3*b*k**4-k**2*lam)*ia*ik**2/2+7*ss[1]*k**2*ia/6-S*k*ks[1]*ia/3
    V=X3-S*ia*D(Y3)-C*D(D(R))
    A0=2*(ss[1]*k*ks[1]+ss[2]*k**2)
    B0=2*ss[1]*(k*ks[2]-ks[1]**2)+2*ss[2]*k*ks[1]+ss[3]*k**2
    G=V-ia*(A0*D(R)+B0*R)
    L=c+W**2
    U=a*ss[1]
    F=a*ss[2]
    B1=(6*X*a*lam+k**2*W*(39*c+36*W**2+56*U)+2*k**2*X*(6*c+7*W**2))*ia**2/6
    B2=k**2*ia**2*(75*c**2+108*c*W**2+110*c*U+33*W**4+206*W**2*U+69*U**2
                  +6*W*(16*X*L+24*X*U+13*F)+24*D(X)*L)/12
    combo=G+2*X*W*ia**2*H-B1*D(R)-B2*R
    if isotropic:return a**3*R,-2*a**2*H,a**3*k**2*combo
    p=2*a**3*R
    h=-4*a**3*(H+k**2*(11*L+6*U)*R/6)+a**3*(a*lam+2*P2)*R
    g=4*a**5*combo-a**3*(-7*a*lam*W+a*P1-2*P2*W)*D(R)
    g=g+X*(a*P1-2*P2*W+a*lam*W)*p-(c-2*W**2-4*Z)*h
    return p,h,g

def grade(m):
    return sum(m[17:23])+m[0],sum((j+1)*n for j,n in enumerate(m[17:23]))+sum(j*n for j,n in enumerate(m[23:]))

def layer(f,i,j=None):
    return A.from_dict({m:v for m,v in f.items() if grade(m)[0]==i and (j is None or grade(m)[1]==j)})
