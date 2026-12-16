from pathlib import Path
import sys
sys.path.insert(0,'../A139')
from Split139 import *
dp=der(p0)
for key,qq in zip(['p','m','n','dp','F','L'],[p0,m0,n0,dp,m0+dp,dp-m0]):
    print(key,len(qq),den(qq),qq.degrees()[:12])
    for yy in [f,l,u]:
        t0=qq.diff(yy)
        print('partial',yy,len(t0),str(t0)[:190])
F1=m0+dp
L1=dp-m0
N1=2*n0-n0.diff(f)*F1-n0.diff(l)*L1
print('N1',len(N1),N1.degrees()[:12])
S1=(N1-N1.diff(u)*p0)/2
print('S1',len(S1),S1.degrees()[:12],den(S1),min(m[10] for m in S1))
print(coeff(S1,0))
dv0= D[v]
dx0= D[x]
U0=-p0+u
F0=-F1/2+f
V0=dv0-f+F0-F0.diff(u)*p0
print('V0',len(V0),den(V0),V0.degrees()[:12],min(m[10] for m in V0))
X0=dx0-p0
print('X0',len(X0),den(X0),X0.degrees()[:12])
P0=V0*g+v*D[g]+der(E)
print('P0',len(P0),den(P0),P0.degrees()[:12])
print('init',coeff(P0,0))
NF=6*a*n0.diff(f);NL=6*a*n0.diff(l);NU=18*a*N1.diff(u)
for key,val in [('NF',NF),('NL',NL),('NU',NU),('U',U0),('X',X0),('V',V0),('P',P0)]:
 print(key,len(val),den(val),[min(m[j] for m in val) for j in range(12)],val.degrees()[:12])
dZ=D[g]*X+g*(X0-D[z]*g-z*D[g])
dX=dZ+D[g]*V+g*(V0+2*D[z]*g+2*z*D[g])
for key,val in [('dZ',dZ),('dX',dX),('dP',P0),('dX-dP',dX-P0)]:
 print(key,len(val),den(val),[min(m[j] for m in val) for j in range(12)],val.degrees()[:12])
 print('axis',sy.factor(coeff(val,0).as_expr()))
print('s axis',sy.factor(coeff(S1,0).as_expr()))
Xi=g*(X+V)
Zc=g*X
Faxis=-p*((2+Zc)*Xi+Zc*(1+Zc-p))
Xaxis=-(1+2*p+Zc)*Xi
Zaxis=-Xi-(1+p)*Zc-Zc**2
Paxis=-(1+p+Zc+Xi)*p
def peelz(a):
    assert not coeff(a,0)
    return a*inv(z)
Fz=peelz(g*S1-Faxis)
Xz=peelz(dX-Xaxis)
Zz=peelz(dZ-Zaxis)
Pz=peelz(P0-Paxis)
Kf=-3*F1.diff(u)
for key,val in [('Fz',Fz),('Xz',Xz),('Zz',Zz),('Pz',Pz),('Kf',Kf)]:
 print(key,len(val),den(val),val.degrees())
assert 3*(12*a*n0) - (NF*(3*F1)+NL*(3*L1)+NU*p0) == 36*a*S1
assert 3*F1+Kf*p0 == 6*(D[v]-V0)
assert 6*(der(p)-P0)==g*(3*F1+Kf*p0)
assert 6*(der(Xi)-dX)==g*(3*F1+(Kf+6)*p0)
assert der(Zc)-dZ==g*p0
print('p',p0.degrees())
print('Pass')
def peelCore(q):
    out=[]
    for var,gen in [(A,A),(x,X),(v,V),(z,B)]:
        idx=R.gens.index(var)
        a1=zero
        while q.diff(var):
            top=R.from_dict({m:c for m,c in q.items() if m[idx]})
            tr=top*inv(var*gen.diff(var))
            q-=tr*gen
            a1+=tr
        out.append(a1)
    assert not q,str(q)[:140]
    return out
for key,val in [('Fz',Fz),('Xz',Xz),('Zz',Zz),('Pz',Pz)]:
 cfs=peelCore(val)
 print('parts',key,[len(j) for j in cfs], [min(m[0] for m in j) if j else 0 for j in cfs])
 print('limits',key,[str(base(j).as_expr())[:160] for j in cfs])
