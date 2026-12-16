"""Independent BI comparison. Uses the direct series and the finite polynomial
orthogonal projections. Inputs read from the original numerical records.
"""
from joint_search import (gp,num,candidate,prefix_data,size_curve,mag,z0,t,rs,B0,
                      OUT,channels,data,w,O,Q,Z)
from analytic_reference import projected,polynomials,load_inputs,minnorm,matrix
import numpy as np


def run():
    p0=candidate(12,3)
    p1=candidate(13,3)
    # Compare values at the two extra radii by evaluating trigonometric
    # functions rather than by applying Clenshaw's recurrence.
    src=data(OUT/"blind801/shaped/summary.json")
    extra={}
    for u in [Q(1,25),Q(3,50)]:
        v=num(u)/rs[-1]
        r=z0+2*v*v/(1-t[0])
        a=gp.acosh(-r)
        y=matrix([gp.cosh(a*i)*(-1)**i for i in range(14)])
        z=matrix([v**abs(m)/wt for wt,m in zip(w,channels)])
        measured=matrix([src["B1_T"][src["rhos"].index(num(u))][src["ms"].index(k)] for k in channels])*10**6
        for p in (p0,p1):
            out=B0*(p@y[:p.shape[1]])*z*10**6
            extra[p.shape[1]-1,u]=(out,mag(w*out),mag(w*(out-measured)))
    costs=prefix_data(8)
    tail=num("1.7e-8")*8**13/size_curve(p1,8)
    traj=data(OUT/"annulus/joint.json")
    for key,p in [("degree12",p0),("degree13",p1)]:
        a=traj[key]
        # Independently solved Hilbert coordinates carry sqrt(angular weight).
        dmax=max(max(max(Z,num(row[0])-v,v-num(row[1])) for v,row in zip(vs,rows,strict=True))
                 for vs,rows in zip(p/w[:,None],a["coeff"],strict=True))
        assert dmax<num("1e-32"),dmax
        print(key,"coefficient mismatch",float(dmax))
        for r,t0 in a["inner"].items():
            v,z0a,delta=extra[p.shape[1]-1,Q(r)]
            for y,j in zip([*v,z0a,delta],[*t0["model_uT"],t0["model_norm_uT"],t0["residual_uT"]],strict=True):
                assert num(j[0])<=y<=num(j[1])
    vals=[base-1.7e-8*slope for base,slope,_ in costs]
    assert max(abs(a-float(b["ratio_lo"])) for a,b in zip(vals,traj["low_tail"],strict=True))<1e-12
    cover=data(OUT/"annulus/continuum.json")["proof"]["P"]["cover"]
    lo=O*10000
    for a,b in zip(cover[:len(traj["small_scales"])],traj["small_scales"],strict=True):
        assert a["left"]==b["left"] and a["right"]==b["right"]
        gain=num(a["fit_lo"])/size_curve(p1,Q(a["right"]))
        assert abs(float(gain)-float(b["ratio_lo"]))<1e-11
        lo=min(lo,gain)
    print("ratios",min(vals),float(lo),float(tail))
    assert min(lo,min(vals),tail)>2
    print("PASS direct series, projected coefficient tails and independent inner evaluations")


if __name__=="__main__":
    if not __debug__:raise RuntimeError("no -O")
    run()
