from shift import *
dz=-w*w-a*b+a*(l-2*t)/k**2-a**2/k**4
def Du(z):
 rates0=[(k,k*x),(w,dz),*zip(L,L[1:]),*zip(V,V[1:])]
 return S.expand(sum(S.diff(z,a0)*b0 for a0,b0 in rates0))
def orig():
 r=full(R)
 h=S.expand(full(H3)+a*t*r)
 j=full(J)
 # z = w + i a/k²
 z=w+I*a/k**2
 A0=6*x*x*z-24*x*z**2+15*z**3-12*x*d+21*d*z+6*e
 A1=-12*x*x+37*x*z-13*z**2+12*d
 A2=7*(x-z)
 g=S.expand(3*a*a*j-I*a*(A0*r+A1*Du(r)+A2*Du(Du(r)))-6*z*(z-x)*h-3*z*Du(h))
 return r,h,g
def split(u):
 R0=S.expand((u+u.xreplace({I:-I}))/2)
 I0=S.expand((u-u.xreplace({I:-I}))/(2*I))
 assert not R0.has(I) and not I0.has(I)
 return R0,I0
def report():
 for zz,lvl in zip(orig(),[2,3,4]):
  r=restrict(zz,lvl)
  print('layer',lvl,len(zz.as_ordered_terms()),len(r.as_ordered_terms()),Counter(grade(u)[1] for u in r.as_ordered_terms()),flush=True)
  for v in split(r):print(len(v.as_ordered_terms()),S.factor(S.denom(S.cancel(S.together(v)))))
if __name__=='__main__':report()
