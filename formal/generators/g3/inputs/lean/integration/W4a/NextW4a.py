from pathlib import Path
import sys
sys.path.insert(0,'../A140')
from Factor140 import *
# Omit exactly the ideal (A^3 z, A^2 z^2).
def cut144(q):
    return R.from_dict({m:c for m,c in q.items() if m[7]<2 or m[2]==0 or (m[2]==1 and m[7]==2)})
Split139.trim=cut144
# Basis used for quadratic part. Lift U,F,L at order zA.
R0=A*a*d*w
J0=A*I*a*d*(6*lam-2*pr[0])
lin=[X-5*R0,-2*B-R0,5*R0+X+B-J0,zero,zero,X,V,B,A]
def pull(q):
    raw=split(q)
    rs=[base(k) if j in (3,4) else orbit(k) for j,k in enumerate(raw)]
    diff=[rr-k for rr,k in zip(raw,rs)]
    p=[]
    for i,t0 in enumerate(diff):
        if i in [3,4]:
            p.append([])
        else:p.append(err(t0))
    k=[sum([T*base(s0) for s0,T in zip(r1,[A,zero,X,V,B])],zero) for r1 in p]
    return rs,z*sum((a1*b1 for a1,b1 in zip(k,lin)),zero),p,k,diff
def output(q):
    lowed,d2,p,k,df=pull(q)
    return poly(lowed)+d2,d2
full=[p0,m0*3,n0*12*a]
est=[output(qq)[0] for qq in full]
full.append(der(est[0]))
est.append(output(full[-1])[0])
otype=[]
data={}
def collect(tag,raw,tgt):
    res=pull(raw-tgt)
    assert not any(res[0]),(tag,pretty(res[0]))
    assert not res[1],(tag,'left',sy.factor(res[1].as_expr()))
    print('collect',tag,len(raw),len(tgt),sum(len(e) for p in res[2] for e in p),den(tgt),min(m[10] for m in tgt),flush=True)
    data[tag]=(raw,tgt,res)
for tag,a1,b1 in zip('CHGD',full,est):
    collect(tag,a1,b1)
# Keep the pure-orbit coefficient functions of g in the linear rows.
# On the quadratic corrections only the constant part of each weight survives.
def add_obs(j):
    left=est[[2,4,5][j]]
    scale=[12*a,one,one][j]
    outs,wts=red[j]
    n=[1,6,6][j]
    prv=[one,12*a,72*a][j]
    w0=[tt*scale*prv*n for tt in [wts[0],wts[1]/3,wts[2]]]
    inputs=[est[0],est[1],est[3]]
    raw=n*left-sum((v1*f1 for v1,f1 in zip(w0,inputs)),zero)
    obs=prv*n*scale*poly(outs)+left*n-n*poly(pull(left)[0])-sum((base(v1)*pull(f1)[1] for v1,f1 in zip(w0,inputs)),zero)
    print('obs',j,len(obs),den(obs),min(m[10] for m in obs),flush=True)
    collect('QRT'[j],raw,obs)
    otype.append((obs,n,scale,w0))
    if j<2:
        full.append(der(obs))
        est.append(output(full[-1])[0])
        collect('JK'[j],full[-1],est[-1])
for j in range(3):add_obs(j)
endmix=sum([ta*x0[0] for ta,x0 in zip([36*alpha0,6*alpha1,alpha2],otype)],zero)
print('endmix',len(endmix),flush=True)
def last(tag,y):
    out=output(y)[0]
    assert den(out)==1
    collect(tag,y,out)
    print(tag,pretty(pull(y)[0]),flush=True)
    return out
lead=last('L',endmix)
step=last('Y',der(lead))
def centerVal(q,phi):
    F=(2*R0+J0)
    Xt=F*(1-phi)
    Vt=-Xt
    Bt=F*(1-3*phi/2)
    prg=pull(q)[2]
    return sum((t1*t2 for t1,t2 in zip(
        [sum((T*base(s0) for s0,T in zip(r1,[A,zero,Xt,Vt,Bt])),zero) for r1 in prg],
        [Xt-5*R0,-2*Bt-R0,5*R0+Xt+Bt-J0,zero,zero,Xt,Vt,Bt,A])),zero)
for phi in [zero,one]:
    for tag in ['L','Y']:
        q1=data[tag][1]
        t1=centerVal(q1,phi)*inv(432*a*A*A)
        print('coeff',phi,tag,sy.factor(t1.as_expr()),flush=True)
# f,x,v,u are formal placeholders for A,X,V,B only in this quadratic form.
def bilinear(q):
    c0=pull(q)[2]
    rs=[sum((T*base(s0) for s0,T in zip(r1,[f,zero,x,v,u])),zero) for r1 in c0]
    tR=f*a*d*w
    tJ=f*I*a*d*(6*lam-2*pr[0])
    return sum((t1*t2 for t1,t2 in zip(rs,[x-5*tR,-2*u-tR,5*tR+x+u-tJ,zero,zero,x,v,u,f])),zero)
bb=[bilinear(q0) for q0 in [lead,step]]
