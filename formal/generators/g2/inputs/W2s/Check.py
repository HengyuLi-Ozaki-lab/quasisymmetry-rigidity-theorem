"""Independent Laurent multiplication over Q[i], modulo eta^6.
Only inputs are the Lean rows, the multiplier certificate and the proposed answer.
"""
import sys,json,operator
from collections import Counter
from functools import cache
from Rows import readfile,tables,collected,Q

def shifted(p,c,**slots):
    v=[0]*62
    for i,j in slots.items():v[int(i[1:])]=j
    return [(tuple(map(operator.add,m,v)),a*c) for m,a in p.items()]
def sources():
    r,d,dd,y,f=tables()
    # FaceZ.shiftedH 2, cancellation before substitution.
    h=collected([*y.items(),*shifted(dd,Q(-1,6),v0=2),*shifted(d,Q(1,6),v0=2,v41=1),
        *shifted(r,Q(5,6),v0=2,v2=1,v3=1),*shifted(r,Q(5,6),v0=2,v41=2),
        *shifted(r,-2,v2=1,v52=1)])
    print('H after cancellation',len(h))
    return r,d,h,f
names='E u t s z X Y DX DY D2Y w b lam K p2_0 p2_1 p2_2 m2_0 m2_1 m2_2 f3_0 f3_1 f3_2 f3_3 n2 I'.split()
zero=(0,)*len(names)
def product(a,b):
    for m,c in a.items():
        for n,d in b.items():
            if m[0]+n[0]>5:continue
            key=tuple(map(operator.add,m,n))
            if key[-1]==2:yield key[:-1]+(0,),-c*d
            else:yield key,c*d
class L(dict):
    def __add__(self,o):
        p=L(self)
        for m,c in lift(o).items():
            p[m]=p.get(m,0)+c
            if not p[m]:del p[m]
        return p
    __radd__=__add__
    def __neg__(self):return L((m,-a) for m,a in self.items())
    def __sub__(self,o):return self+-lift(o)
    def __rsub__(self,o):return o+-self
    def __mul__(self,o):return L(collected(product(self,lift(o))))
    __rmul__=__mul__
    def __pow__(self,n):
        if n<0:
            (m,c),=self.items()
            assert m[0]==0 and m[-1]==0
            return L({tuple(n*j for j in m):Q(c)**n})
        if n==0:return lift(1)
        if n==1:return self
        p=self**(n//2)
        return p*p if n%2==0 else self*(p*p)
    def __truediv__(self,o):return self*lift(o)**-1
def lift(n):return n if isinstance(n,L) else L({zero:n}) if n else L()
generators={n:L({zero[:i]+(1,)+zero[i+1:]:1}) for i,n in enumerate(names)}
E,u,t,s,z,x,y,dx,dy,ddy,w,b,l,r5,r6,r7,r8,*others,I=generators.values()
P=u-2
a=I*s/2
# Chart2q with Z independent. Use 1/(2a) = -I/s.
q=-P*u+E*x
f=q+2*P**2
j=(5*P-2)*q+E*dx+6*P**3
d=2+E*y
g=E*dy+(P+d)*d
i=E*ddy+(q+E*dy)*d+(P+d)*E*dy+(2*P+d)*g
A=s*(1-E*w)+E*z
w1=A/t-w*w-a*b
B=s*(P-E**2*w1)+E*z*d
w2=(B-2*A)/t-2*E*w*w1
C=s*(f-E**2*w2)+E*z*g
w3=(C-4*B+(4-2*P)*A)/t-2*E**2*w1**2-2*E*w*w2
D=s*(j-E**2*w3)+E*z*i
slot={41:w,42:lift(1),43:P,44:f,45:j}
slot.update(enumerate([a,b,l,r5,r6,r7,r8,*others],2))
slot.update(enumerate([-I/s*v for v in [a*l*E-a*a*E**2/t-A,2*a*a*E**2/t-B,
        -a*a*E**2*(4-2*P)/t-C,-a*a*E**2*(-8+12*P-2*f)/t-D]],52))
assert len(others)==8 and -I/s*(2*a)==lift(1)
@cache
def powers(j,n):return slot[j]**n
def report(label,a):
    print(label,len(a),sorted(Counter(m[0] for m in a).items()),flush=True)
    return a
def evaluated(p,depth):
    out=L()
    for m,v in p.items():
        assert m[0]%2==0
        kt=m[0]//2
        weight=kt+sum((j-41 if j<52 else j-51)*n for j,n in enumerate(m) if j>=42)
        n=depth-weight
        assert n>=0
        if n>5:continue
        term=v*E**n*t**kt
        for k in range(1,62):
            if not m[k]:continue
            if k==2 and m[k]<0:term*=(-2*I/s)**(-m[k])
            else:term*=powers(k,m[k])
        out+=term
    return out
def multiplier(packet):
    result=L()
    for re,im,*row in packet:
        v=dict(row)
        degree=2+v.pop('E',0)+sum(v.get(j,0) for j in ('X','Y','DX','DY','D2Y'))
        assert degree>=0
        if degree>5:continue
        prod=E**degree*(Q(re)+Q(im)*I)
        for key,pow in v.items():prod*=(P if key=='p' else generators[key])**pow
        result+=prod
    return result
def main():
    print(sys.version)
    factors=json.loads(readfile('factors.json'))
    ans=json.loads(readfile('../W2q/trio.json'))
    r,d,h,f=sources()
    out=report('rhs/72',evaluated(f,9)/72)
    for label,raw,n in [('R',r,4),('D',d,5),('H',h,5)]:
        row=report('row '+label,evaluated(raw,n))
        mul=report('mult '+label,multiplier(factors[label]))
        out-=report('product '+label,row*mul)
    report('residue',out)
    theta=s*t/z
    lhs=report('cleared',144*u**2*s**2*t**3*theta**3*out)
    assert ans['names']=='a b l r5 r6 r7 r8 s u t w X Y B z'.split()
    rhs=L()
    for n in (3,4,5):
        for coeff,pows in ans['rows']['H'+str(n)]:
            assert len(pows)==15 and pows[13]==0
            term=E**n*coeff
            for sym,k in zip([a,b,l,r5,r6,r7,r8,s,u,t,w,x,y,None,theta],pows):
                if k:term*=sym**k
            rhs+=term
    diff=report('discrepancy',lhs-rhs)
    if diff:print(list(diff.items())[:2])
    assert not diff
    print('PASS orders 0 through 5 of (L), original Lean coefficients, exact over Q[I]/(I^2+1).')
if __name__=='__main__':main()
