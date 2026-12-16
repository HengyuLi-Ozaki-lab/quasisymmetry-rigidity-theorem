from AB import *
from collections import Counter
I=S.I
V=names[52:62]
L=names[42:52]
Z=names[41]
def grade(e):
 m=e.as_powers_dict()
 n=sum((i+1)*m.get(v,0) for i,v in enumerate(L))+sum((i+1)*m.get(v,0) for i,v in enumerate(V))+m.get(Z,0)
 p0=sum(m.get(v,0) for v in V)
 return n-2*p0,n
def deriv(z):
 return S.expand(sum(S.diff(z,a0)*b0 for a0,b0 in rates))
rates=[(k,k*x),(w,-w**2-a*b-2*a*V[0]/k**2),*zip(L,L[1:]),*zip(V,V[1:])]
ts=[V[0]+I*(w-x)+l/2]
for ii in range(5):ts.append(deriv(ts[-1]))
slots=dict([(w,w-I*a/k**2),*zip(V,ts)])
def full(raw):
 return coeffs(raw,lambda a,b:True)
def transform(raw):
 return S.expand(full(raw).xreplace(slots))
def restrict(f,n):
 return S.expand(sum(t for t in f.as_ordered_terms() if grade(t)[1]>=n))
def make():
 r=transform(R)
 h=transform(H3)+a*ts[0]*r
 j=transform(J)
 A0=6*x*x*w-24*x*w*w+15*w**3-12*x*d+21*d*w+6*e
 A1=-12*x*x+37*x*w-13*w*w+12*d
 A2=7*(x-w)
 g=S.expand(3*a*a*j-I*a*(A0*r+A1*deriv(r)+A2*deriv(deriv(r)))-6*w*(w-x)*h-3*w*deriv(h))
 return S.expand(r),S.expand(h),g
if __name__=='__main__':
 for f0,lvl in zip(make(),[2,3,4]):
  print('raw',len(f0.as_ordered_terms()),'maximal grade',max(grade(u)[0] for u in f0.as_ordered_terms()))
  f0=restrict(f0,lvl)
  print('restricted',len(f0.as_ordered_terms()),Counter(grade(t) for t in f0.as_ordered_terms()))
  head=S.expand(sum(t for t in f0.as_ordered_terms() if grade(t)[0]==lvl))
  print('head',len(head.as_ordered_terms()),S.factor(head.xreplace({w:-1,**dict.fromkeys(L,0),**dict.fromkeys(V[2:],0),V[1]:-V[0]})))
