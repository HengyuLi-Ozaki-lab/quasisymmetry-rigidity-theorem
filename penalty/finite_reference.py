"""Independent numerical reconstruction of the signed response test and DESC rms.

Uses only the secondary implementations for angular synthesis and matrix input.
No signed VMEC coefficient tables, saved controls, or projected active set are
needed to obtain the two response distances.
"""
from itertools import combinations
import numpy as np
from reach_reference import matrices, angle_matrix, load, RES
from spectra_reference import mask_field, rms


def boundary(modes, source):
    """Synthesize the two VMEC series. Project only onto the n=3 basis."""
    theta = np.arange(59)*2*np.pi/59
    tor = np.arange(17)*2*np.pi/17
    out = np.zeros((theta.size, tor.size, 2))
    for i,tag in enumerate(("rbc","zbs")):
        fun = (np.cos,np.sin)[i]
        for line in source[tag]:
            out[:,:,i] += line["value"]*fun(-line["m"]*theta[:,None]-line["n"]*tor[None,:])
    trig = np.array([np.cos(tor),np.sin(tor)])
    basis = np.einsum("xjkl,ky->xyjl",angle_matrix(modes,theta),trig)
    values = np.linalg.lstsq(basis.reshape(-1,len(modes)),out.ravel(),rcond=None)[0]
    return values


def projected_distance(z, predictions):
    """Find the closest convex mixture by enumerating all nonempty faces."""
    best = np.inf
    winner = None
    for k in range(1,len(predictions)+1):
        for subset in combinations(range(len(predictions)),k):
            p = predictions[list(subset)]
            disp = z-p[0]
            if k>1:
                diff = (p[1:]-p[0]).T
                b = np.linalg.lstsq(diff,disp,rcond=None)[0]
                if min(b)<0 or sum(b)>1:
                    continue
                disp = disp-diff@b
            size=np.linalg.norm(disp)
            if size<best:
                best,winner = size,subset
    return best,winner


def gap():
    modes,_,models,_ = matrices()
    for arm,expected in (("rigid",201.2305845),("shaped",78.1970835)):
        folder = RES/"blind801"/arm
        x = boundary(modes,load(folder/"input.json"))
        with np.load(folder/"field.npz",allow_pickle=False) as z:
            _,f,r = mask_field(z)
        keep = (r>=.08)&(r<=.30)
        ds = np.diff(r[keep]**2)
        w = np.zeros_like(r[keep])
        w[:-1] = w[1:] = ds
        w[1:-1] = ds[:-1]+ds[1:]
        w /= 2*ds.sum()
        h = np.sqrt(w[:,None])*f[keep]/2
        h[:,8] *= np.sqrt(2)
        value,face = projected_distance(h.ravel(),models@x)
        print(arm, "distance in uT", 1e6*value, "active", face)
        assert face==(0,) and abs(1e6*value-expected)<1e-6


def desc():
    """Synthesize the real product series at two truncations."""
    root = RES/"feedback14"
    for arm in ("rigid","shaped"):
        saved=load(root/(arm+".json"))
        with np.load(root/(arm+".npz"),allow_pickle=False) as v:
            for suffix in ("","h"):
                m,n = v["mn"+suffix].T
                def basis(indices):
                    k=2*int(max(abs(indices)))+1
                    t=np.arange(k)*2*np.pi/k
                    arg=abs(indices[:,None])*t
                    return np.where(indices[:,None]<0,np.sin(arg),np.cos(arg))
                wave=np.einsum("sk,km,kn->smn",v["B"+suffix],basis(m),basis(n),optimize=True)
                wave-=np.mean(wave,axis=2,keepdims=True)
                data=[rms(wave,v["rho"],lo,hi) for lo,hi in ((.08,.30),(.30,.95))]
                rec=saved["fine"] if suffix else saved
                np.testing.assert_allclose(data,[rec["core_T"],rec["outer_T"]],atol=5.e-14,rtol=0.)
                print("DESC", arm, max(m), max(n), "core and outer (mT)", *[1000*x for x in data])


if __name__=="__main__":
    gap()
    desc()
    print("PASS independent convex projection and angular synthesis")
