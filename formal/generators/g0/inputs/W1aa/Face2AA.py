from pathlib import Path
exec(Path('../W1z/probe.py').read_text().split("if __name__")[0])
J=sum1(P['X0'],neg(prod(k,k,w,inv(a),inv(a),inv(lit(6)),R3)),neg(prod(k,k,sum1(prod(a,b),prod(lit(2),w,w)),inv(a),inv(a),inv(lit(3)),R2)),neg(prod(k,k,b,w,inv(a),inv(lit(2)),R1)))

J=sum1(J,neg(prod(lit(5),inv(lit(6)),k,k,b,sum1(prod(w,w),prod(a,b)),inv(a),R)))
P0=prod(a,R)
P1=sum1(H,neg(prod(lit(2),a,t,R)))
J0=sum1(prod(lit(3),a,a,J),prod(lit(7),t,a,R2))
K1=sum1(prod(lit(25),w,t),neg(prod(lit(12),x,t)),prod(lit(12),atom(53)))
J1=sum1(J0,prod(K1,a,R1))
K2=sum1(prod(lit(24),atom(54)),neg(prod(lit(63),w,w,t)),prod(lit(24),w,x,t),prod(lit(40),a,b,t),prod(lit(84),w,atom(53)),neg(prod(lit(48),x,atom(53))),neg(prod(lit(180),inv(prod(k,k)),a,t,t)))
J2=sum1(prod(lit(4),J1),prod(K2,a,R))
for c,z,n in [('J2',J2,3)]:
 support(c,z)
 for i,j in sorted(faces(z),reverse=True):
  if j+i>=n-1 and 2*j+i>=2*n:
   print(c,i,j)
   printface(z,(i,j))
