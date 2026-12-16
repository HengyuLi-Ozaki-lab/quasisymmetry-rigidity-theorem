"""Independent numerical checks of axis ablations and the interpolation limit."""
from anchor_reference import (Z,O,OUT,Y,num,data,mag,lower,t,z,matrix,full,
               inputs,projected,rhs,solve,minnorm,cholesky,factor,Q,np)
from anchor_audit import trial,geometric,DIR
from analytic_reference import q0


def run():
    out=data(DIR/"ablation.json")
    n=0
    for key,v in out["fixed"].items():
        lam=Q(key)
        L,C,u=factor((6,),lam)
        A=np.hstack([row[:,-2:] for row in np.hsplit(C,7)])
        for sign,code in ((0,"zero"),(None,"no_rows"),(1,"P"),(-1,"reverse")):
            for name,y in (("observations",Y),("zero_core",Y*0)):
                R=v[code][name]
                f=np.hstack([np.r_[lower(L[:-2,:-2],a),Z,Z] for a in np.hstack((u,y))])
                x=mag(f) if sign is None else mag(np.r_[f,minnorm(A,sign*rhs-C@f)[0]])
                assert num(R[0])<=x<=num(R[1])
            for k in ("anchor_demo","free_threshold"):
                r=v[code][k];M=num(v[k])
                if r["status"]=="zero":
                    assert x<=M
                else:
                    p,e=trial((6,),lam,num(r["tau"]),sign)
                    assert p<=M
                    from analytic_reference import B0
                    a,b=map(num,r["mT"])
                    assert a<=e*B0*1000<=b
                n+=1
    print("PASS",n,"prices, including zero, signed and reversed drives")
    tr=data(DIR/"edge.json")["rows"]+data(DIR/"anchor_cover.json")["rows"][1:]
    lo=geometric(q0,True)
    ratios=[]
    for t0 in tr:
        if t0["right"]=="infinity":
            # Direct coefficient elimination at degree 12 and the high-order tail.
            lam=O*16
            v=np.r_[inputs((6,))[0],z]
            a=full((len(v),110));a[:,0]=O;a[:,1]=v/lam
            for k in range(2,a.shape[1]):a[:,k]=2*v*a[:,k-1]/lam-a[:,k-2]/lam**2
            U=a[:,:13]
            p=mag(U.T@solve(U@U.T,np.hstack([u,Y]).T))
            B=a[:,:12]
            h=np.r_[Z*B[0],O]
            h[:-1]=-solve(B[:-1]@B[:-1].T,B[:-1]@B[-1])
            assert mag(B.T@h)<num('1e-45')
            lo=mag(h@np.hstack([u,Y*0]).T)/mag(h@a)
            ratios.append(lo/p)
        else:
            r=Q(t0["right"])
            L,_,obs=factor((6,),r) if r>=2 else geometric(num(r))
            p=mag(lower(L[:-2,:-2],np.hstack([obs,Y]).T))
            ratios.append(lo/p)
            lo=mag(lower(L[:-2,:-2],np.hstack([obs,Y*0]).T))
    assert all(abs(num(v)-x)<num("1.1e-13") for v,x in zip(out["pure"]["core_lower_ratios"],ratios,strict=True))
    print("PASS",len(ratios),"pure interpolation cells, smallest ratio",float(min(ratios)))


if __name__=="__main__":
    if not __debug__:raise RuntimeError("no -O")
    run()
