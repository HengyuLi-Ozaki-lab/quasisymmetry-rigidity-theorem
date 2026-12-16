from Layers81 import *
def trunc(F,n,j):
    return (*F[:3],{m:v for m,v in F[3].items() if (lambda N,J,k:J>=j or (J==j-1 and N>=n))(*grad(m,F))})
def duo(u,v):return plus(mul(u[0],v[0]),mul(u[1],v[1]))
def wedge(u,v):return sub(mul(u[0],v[1]),mul(u[1],v[0]))
def vec(i):return (prod(lit(2),aa,inv(k),atom(i+17)),prod(k2,aa,atom(i+23)))
r0=(prod(lit(2),aa,sub(x,W)),sub(prod(k2,plus(R,w1)),mul(a2,inv(k2))))
v0=vec(1);a0=vec(2);j0=vec(3)
N=duo(r0,r0)
L=duo(r0,v0)
C=wedge(v0,r0)
B2=duo(v0,v0)
def syn(P,H,G):
    return lin((1,N,der(G)),(-1,L,der(der(P))),(-1,C,der(H)),
        (-3,plus(duo(r0,j0),duo(v0,a0)),P),(-3,wedge(a0,r0),H),(6,L,G),(1,B2,der(P)))
P=prod(aa,a2,p)
H=prod(lit(-2),a2,h)
G=prod(aa,a2,k2,ans)
def top81():
    return syn(trunc(P,8,2),trunc(H,10,3),trunc(G,12,4))
if __name__=='__main__':
    Q=top81()
    print('syzygy',len(Q[3]),'max',max(grad(m,Q)[0] for m in Q[3]),max(grad(m,Q)[1] for m in Q[3]))
    layers(Q,18,5)

