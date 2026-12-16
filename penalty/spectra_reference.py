"""Second implementation of the observable on archived data. No design/solver imports.

Uniform-grid cubic interpolation from the continuity equations and physical
angle synthesis are independent of the SciPy/Parseval implementation.
"""
import json
from pathlib import Path
import numpy as np
OUT=Path(__file__).resolve().parent/"results"


def read(path):
    return json.loads(path.read_text())


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)

SAMPLES=np.r_[np.arange(4,41,2),np.arange(45,96,5)]/100.


def spline(s,values,x):
    """Uniform knots and not-a-knot end conditions, solved with Thomas elimination."""
    h=1/len(s)
    require(max(abs(s-h*(np.arange(len(s))+.5)))<2e-14,"nonuniform knots")
    require(min(x)>=s[0] and max(x)<=s[-1] and len(s)>=5,"insufficient grid")
    rhs=6*np.diff(values,n=2,axis=0)
    second=np.empty_like(values)
    second[1]=rhs[0]/6
    second[-2]=rhs[-1]/6
    n=len(s)-4
    y=rhs[1:-1].copy()
    y[0]-=second[1]
    y[-1]-=second[-2]
    a=np.full(n,4.)
    for i in range(1,n):
        a[i]-=1/a[i-1]
        y[i]-=y[i-1]/a[i-1]
    second[-3]=y[-1]/a[-1]
    for i in range(n-2,-1,-1):second[i+2]=(y[i]-second[i+3])/a[i]
    second[0]=2*second[1]-second[2]
    second[-1]=2*second[-2]-second[-3]
    idx=np.clip(np.floor(x/h-.5).astype(int),0,len(s)-2)
    t=(x/h-.5-idx)[:,None]
    u=1-t
    return (u*values[idx]+t*values[idx+1]+
            ((u**3-u)*second[idx]+(t**3-t)*second[idx+1])/6)


def angle_field(m,n,b):
    """Evaluate the trigonometric series on an alias-free double-period grid."""
    require((n%3==0).all() and np.isfinite(b).all(),"bad spectrum")
    m=np.asarray(m,int); k=np.asarray(n,int)//3
    L,H=2*int(max(abs(m)))+3,2*int(max(abs(k)))+3
    grid=np.zeros((len(b),L,H),complex)
    modes=set()
    for j,(i,l) in enumerate(zip(m,k,strict=True)):
        if not l: continue
        require((i,l) not in modes and (-i,-l) not in modes,"duplicate harmonic")
        modes.add((i,l))
        # u = -theta, n=3k. cos(m theta + k (3 zeta)).
        grid[:,i,l]=b[:,j]/2
        grid[:,-i,-l]=b[:,j]/2
    field=np.fft.ifft2(grid,norm="forward")
    require(abs(field.imag).max()<1.e-12,"not real")
    return field.real


def rms(wave,rs,lo,hi):
    keep=(rs>=lo)&(rs<=hi)
    e=np.mean(wave[keep]**2,axis=(1,2))
    return float(np.sqrt(np.sum(np.diff(rs[keep]**2)*(e[1:]+e[:-1]))/(2*(hi**2-lo**2))))


def mask_field(a):
    s,m,n,b=(a[k] for k in ("s","xm","xn","b"))
    require(np.all(m==m.astype(int)) and np.all(n==n.astype(int)),"fractional mode")
    cols=n!=0
    m,n,b=m[cols],n[cols],b[:,cols]
    samples=SAMPLES[SAMPLES**2>=s[0]]
    keep=samples*samples
    p=np.maximum(0,np.minimum(m,3))
    y=spline(s,b/np.sqrt(s[:,None])**p,keep)*samples[:,None]**p
    wave=angle_field(m,n,y)
    a1,b1=wave.shape[1:]
    t=2*np.pi*np.arange(a1)[:,None]/a1
    z=2*np.pi*np.arange(b1)[None,:]/b1
    parts=[]
    for j in range(-8,9):
        mode=(np.cos(j*t)*np.cos(z) if j>=0 else np.sin(-j*t)*np.sin(z))
        parts.append(np.mean(wave*mode,axis=(1,2))*(4 if j else 2))
    return [rms(wave,samples,.08,.30), rms(wave,samples,.30,.95)],np.column_stack(parts),samples


if __name__ == "__main__":
    for folder in sorted(OUT.glob("*/*/field.npz")):
        with np.load(folder,allow_pickle=False) as data:
            energies,sector,rho=mask_field(data)
        record=read(folder.parent/"summary.json")
        indices=[record["rhos"].index(u) for u in rho]
        np.testing.assert_allclose(sector,np.array(record["B1_T"])[indices],rtol=4e-11,atol=2e-14)
        item=read(folder.parents[1]/"acceptance.json")
        expected=item.get(folder.parent.name,item)
        np.testing.assert_allclose(1000*np.array(energies),[expected["core_mT"],expected["outer_mT"]],rtol=5e-12)
        print(folder.relative_to(OUT), "PASS angular synthesis", len(rho), "radii")
