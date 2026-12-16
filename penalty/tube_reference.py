"""AZ cross-check: cylindrical equations, orthogonal Jacobi disks, QR, then SVD.

No original three-row algebra or inverse moment matrix is used. This code
checks numerical minima in the polynomial relaxation, not the analytic proof.
"""
from math import comb,sqrt
from pathlib import Path
import numpy as np
import json
from witness.cylindrical import CASES,DATA,model


def solve(B,p,R):
    # From a free-coordinate graph, express the three dependent coefficients.
    C=np.zeros((3,10))
    C[:,[3,6,7]]=np.eye(3)
    C[:,[0,1,2,4,5,8,9]]=-B[[3,6,7],:7]
    D=B[[3,6,7],7:]
    # Each basis vector is r^|m| P_n^(0,|m|)(2r²/R²-1), normalized at unit RMS.
    columns=[]
    for m,slots in ((0,[0,3]),(1,[1,6]),(1,[2,7]),(2,[4]),(2,[5]),(3,[8]),(3,[9])):
        for n in range((p-1-m)//2+1):
            t=np.zeros(10)
            for i,k in enumerate(slots[:n+1]):
                a=(-1)**(n-i)*comb(n,i)*comb(n+m+i,n)
                t[k]=a*sqrt((2*n+m+1)*(4 if m else 2))/R**(2*i+m)
            columns.append(C@t)
    basis=np.array(columns)
    Q,T=np.linalg.qr(basis,mode="reduced")
    z=Q@np.linalg.solve(T.T,D)
    np.testing.assert_allclose(basis.T@z,D,rtol=1.e-7,atol=1.e-8)
    return float(np.linalg.svd(z,compute_uv=False)[-1])


if __name__=="__main__":
    out={}
    for name,n in CASES:
        B,_=model(DATA[name],n)
        out[f"{name}-{n}"]={str(p):solve(B,p,.1) for p in (4,5,6,8,12,20,32)}
    # Read the rational enclosures only for comparison.
    a=json.loads((Path(__file__).parent/"results/tube.json").read_text())["cases"]
    assert a.keys()==out.keys()
    for key,row in out.items():
        diffs=[]
        for p,c in row.items():
            lo,hi=map(float,a[key]["results"][p]["polynomial_min"])
            diffs.append(max(0.,lo-c,c-hi)/lo)
        print(key,"maximum relative distance to interval",max(diffs),row)
        assert max(diffs)<2.e-8
    print("PASS",sum(map(len,out.values())))
