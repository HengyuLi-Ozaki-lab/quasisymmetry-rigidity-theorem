"""Exact combinations, retaining terms through g^4 (before discarding A*g^4)."""
import sys, pathlib
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]/'A129'))
from Rows129 import *
P,M,N=map(cut,make())
C=1+J*inv(Z)+4*a*w*inv(Z)
E=z*g**2
D={g:g*(1-g*(v+x)+E*C),x:u-E*x*C,z:z*(g*(v+2*x)-2*E*C),
   u:l+(1-g*v-E*C)*u,v:f+g*v*(x-v)-E*C*v,A:-A*E*C,d:d*(E*C-1),
   w:rho*(A*R2[0]+a*a*A*A-a*b-w*w)}
def diff(q):
    assert not q.diff(l) and not q.diff(f)
    return cut(sum((r*q.diff(k) for k,r in D.items()),zero))
def count(r):
    return tuple(len(level(r,m)) for m in range(5))
def report(name,r):
    print(name,len(r),count(r),level(r,0).as_expr(),flush=True)
    pattern={}
    for k,c in r.items():
        pattern.setdefault(k[3:7],[]).append(k[0])
    print(' '.join(''.join(map(str,key))+':'+str(len(a))+'@'+str(min(a)) for key,a in sorted(pattern.items())))
DP=diff(P)
for name,q in zip(('P','DP','M','N'),(P,DP,M,N)):report(name,q)

def mul(a,b):
    return cut(a*b)
F=M+DP
L=DP-M
nf=N.diff(f)
nl=N.diff(l)
U=2*N-mul(nf,F)-mul(nl,L)
nu=U.diff(u)
S=(U-mul(nu,P))/2
for k in [f,l,u]:assert not S.diff(k)
assert level(S,0)==2*(v+2*x+1)
sv=S.diff(v)
assert level(sv,0)==2*one
for name,q in zip(('nf','nl','nu','S','S_v'),(nf,nl,nu,S,sv)):report(name,q)
T=4*diff(S)
rf=T.diff(f)/2
T-=mul(rf,F)
ru=T.diff(u)
T-=mul(ru,P)
assert all(not T.diff(k) for k in (f,l,u))
def divs(q):
    out=zero
    rem=zero
    for j in range(5):
        a=level(q,j)
        while a.diff(v):
            high=max(m[3] for m in a)
            dx=R.from_dict({m:c for m,c in a.items() if m[3]==high})*inv(2*v)
            out+=dx
            q-=mul(dx,S)
            a=level(q,j)
        rem+=a
    assert q==rem
    return out,rem
def error(q):
    return R.from_dict({m:c for m,c in q.items() if m[0]<4 or (m[0]==4 and m[7]==0)})
def integral(q):
    return all(min(m[:10])>=0 and min(m[11:])>=0 for m,c in q.items())
cub=z*(11+32*x)+x*(1+2*x)
adj=z*(19*x+30*x*x-13*z)
tail=(7+38*x)*z+6*x+19*x**2+12*x**3
rs,base=divs(T-mul(sv,g**2*(cub+g*adj-g**2*z*tail)))
assert not cut(base,2)
slow=-level(base,3)*inv(2*g**3*z*A*d)
assert integral(slow)
print('coefficient',len(slow),slow.as_expr())
H=g**2*(cub+g*adj-g*slow*z*A*d-g**2*z*tail)
rs,rem=divs(T-mul(sv,H))
for name,q in zip(('rf','ru','rs','rem'),(rf,ru,rs,rem)):report(name,q)
assert not error(rem)
assert not error(4*diff(S)-mul(sv,H)-mul(rf,F)-mul(ru,P)-mul(rs,S))
for name,q in zip(('P','DP','M','N','nf','nl','nu','S','sv','rf','ru','rs','rem'),(P,DP,M,N,nf,nl,nu,S,sv,rf,ru,rs,rem)):
    assert integral(q)
    print(name,'full',len(q),'through order 3 and pure g^4',len(error(q)))
print('PASS direct differential elimination without beta.')

