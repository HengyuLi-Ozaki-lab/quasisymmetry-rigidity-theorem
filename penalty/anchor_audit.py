"""BJ to BL independent audit. Direct coefficient-space QR via square roots,
geometric sums of complex powers near the endpoint, and a reduced solve
with all anchor observations imposed as hard constraints. No imports from
the analytic kernel, the rational audit or the trial search.
"""
from anchor_reference import (gp,O,Z,num,data,OUT,t,z,z0,H,w,dof,channels,B0,
          rmax,matrix,np,Q,mag,cholesky,lower,minnorm,load_inputs,projected,full,
          solve,eye,rs,q0,d,Y,rhs,inputs,factor)

DIR=OUT/"annulus"


def geometric(lam,edge=False):
    x,y=inputs((6,))
    # Each functional of T_j is a sum of two terms of form c j^k u^j.
    def modes(t,k=0):
        b=gp.sqrt(gp.mpc(t*t-1))
        return [(t+h*b,O/2 if not k else h/(b*(1-glob[0]))) for h in (-1,1)]
    glob=t
    nodes=[(modes(a),0) for a in np.r_[x,z]]
    if not edge:nodes.extend([(modes(z0),0),(modes(z0,1),1)])
    def entries(m,n):
        a,i=m;b,j=n
        total=gp.mpc(0)
        for u,c in a:
            for v,h in b:
                x0=u*v/lam**2
                assert abs(x0)<1
                total+=c*h*(1/(1-x0) if i+j==0 else x0/(1-x0)**2 if i+j==1 else
                        x0*(1+x0)/(1-x0)**3)
        assert abs(total.imag)<num("1e-55")
        return total.real
    G=matrix([[entries(a,b) for a in nodes] for b in nodes])
    L=cholesky(G)
    if edge:return mag(lower(L,np.hstack((y,0*Y)).T))
    return L,projected(L),y


def direct(extra,l):
    L,C,y=factor(extra,l) if l>=2 else geometric(num(l))
    out=[]
    for values in [Y,0*Y]:
        A=np.hstack([v[:,-2:] for v in np.hsplit(C,7)])
        f=np.hstack([np.r_[lower(L[:-2,:-2],r),Z,Z] for r in np.hstack([y,values])])
        h,_=minnorm(A,rhs-C@f)
        out.append(gp.sqrt(mag(f)**2+mag(h)**2))
    return out


def trial(extra,l,tau,sign=1):
    L,C,y=factor(extra,l)
    na=len(extra);n=len(t)
    x=matrix([lower(L[:na,:na],v) for v in y])
    wts=(np.r_[t[1:],t[-1]]-np.r_[t[0],t[:-1]])/(2*(1-t[0]))
    C0=[];T=[];Q0=[];A=[];b=[];h=rhs.copy()*(sign or 0)
    for m,M,v in zip(channels,np.hsplit(C,7),x):
        h-=M[:,:na]@v
        E=np.diag([gp.sqrt(a*u**abs(m)) for a,u in zip(wts,t)])@L[na:na+n]
        B=E[:,na:];g=E[:,:na]@v
        G=B.T@B/tau+eye(n+2)
        T.append(solve(G,M[:,na:].T))
        Q0.append(-solve(G,B.T@g/tau))
        C0.append(M[:,na:]);A.append(B);b.append(g)
    R=np.hstack(C0);U=np.vstack(T)
    q=np.hstack(Q0)
    v=q if sign is None else q+U@solve(R@U,h-R@q)
    if sign is not None:assert mag(R@v-h)<num("1e-42")
    E=mag(np.hstack([M@t+l for M,t,l in zip(A,np.split(v,7),b)]))
    N=gp.sqrt(mag(x)**2+mag(v)**2)
    return N,E


def infinity():
    u,y=inputs((6,))
    m=np.r_[u,z,z0,Z];q=O*16
    H0=full((len(m),120))
    H0[:-1,0]=O;H0[:-1,1]=m[:-1]/q
    H0[-1,1]=2/(1-t[0])/q
    for j in range(2,H0.shape[1]):
        H0[:-1,j]=2*m[:-1]*H0[:-1,j-1]/q-H0[:-1,j-2]/q**2
        H0[-1,j]=(2*z0*H0[-1,j-1]+4*H0[-2,j-1]/(1-t[0]))/q-H0[-1,j-2]/q**2
    U=H0[:-2,:13];V=H0[-2:,:13]
    P=solve(U@U.T,U@V.T).T
    M=H0[-2:]-P@H0[:-2]
    assert mag(M[:,:13])<num("1e-48")
    lower=mag(minnorm(projected(M),rhs-projected(P)@np.hstack((y,0*Y)).flatten())[0])
    # Orthogonal to the thirteen fixed observations inside degrees <=13.
    U=H0[:-2,:14];V=H0[-2:,:14]
    values=np.hstack((y,Y))
    f=(U.T@solve(U@U.T,values.T)).T
    G=V-V@U.T@solve(U@U.T,U)
    h=rhs-projected(V)@f.flatten()
    z1=minnorm(projected(G),h)[0]
    return lower,gp.sqrt(mag(f)**2+mag(z1)**2)


def run():
    report=data(DIR/"anchors.json")["records"]
    runs=0
    for label,extra in [("04",(4,)),("06",(6,)),("both",(4,6))]:
        for l in [Q(5,2),Q(4),Q(8)]:
            a,b=direct(extra,l)
            rec=report[label+"_"+str(l)]
            for k,x in [("fit",a),("invisible",b)]:
                assert num(rec[k][0])<=x<=num(rec[k][1])
            f=rec["demo"]
            N,E=trial(extra,l,num(f["tau"]))
            assert N<=num(f["M"]) and num(f["RMS"][0])<=E<=num(f["RMS"][1])
            assert num(f["analytic"][0])<=N<=num(f["analytic"][1])
            print(label,l,"ratio and conditional price mT",float(b/a),float(E*B0*1000))
            runs+=1
    print("PASS",runs,"anchored comparisons and interior trials")
    l=Q(19,11);lo=geometric(q0,True)
    first=direct((6,),Q(111,64))[0]
    step=data(DIR/"anchor_cover.json")["rows"]
    ext=data(DIR/"edge.json")
    assert num(step[0]["invisible_lo"])<=lo<=num(step[0]["invisible_lo"])+num("1e-29")
    assert num(step[0]["fit_hi"])-num("1e-27")<=first<=num(step[0]["fit_hi"])
    records=ext["rows"]+step[1:]
    # Independently reconstruct the required breakpoints and replay the two limits.
    q=[l+(Q(111,64)-l)/2**j for j in range(32,-1,-1)]+[Q(j,64) for j in range(112,128)]
    q+=[Q(j*2**k,32) for k in [1,2,3] for j in range(32,64)]+[Q(16),None]
    assert len(q)==len(records)
    hi=O*1000;test=None
    fit=lambda x,y:abs(x-num(y))<max(O,abs(x))*num("1e-23")
    for i,(r0,row) in enumerate(zip(q,records,strict=True)):
        assert l==Q(row["left"])
        if r0 is not None:
            assert Q(row["right"])==r0
            a,b=direct((6,),r0)
            if i==0:test=b/a
        else:
            assert row["right"]=="infinity"
            lo,a=infinity()
        assert fit(lo,row["invisible_lo"]) and fit(a,row["fit_hi"]),(l,r0,lo,a)
        hi=min(hi,lo/a)
        lo=b;l=r0
    print("checked",len(q),"pieces, minimum enclosure, interior witness",float(hi),float(test))
    assert num(ext["infimum"][0])<=hi<=test<=num(ext["infimum"][1])
    print("PASS full open-domain separation, including two limits")


if __name__=="__main__":
    if not __debug__:raise RuntimeError("no -O")
    run()
