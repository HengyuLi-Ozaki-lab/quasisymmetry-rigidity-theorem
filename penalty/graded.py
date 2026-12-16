"""Compare order-by-order norms with the six archived coefficient calculations.

The radius parameter here weights individual Taylor orders. These singular
values differ from those of the drive D and from surface or tube penalties.
"""
from fractions import Fraction
import numpy as np
from paths import DATA, HERE, read


def run():
    degree = np.array([0,1,1,2,2,2,3,3,3,3])
    base = np.array([1,.5,.5,1,.5,.5,.5,.5,.5,.5])
    rows = read(HERE/"witness/primitive.json")
    results = {}
    for rec in read(DATA/"graded.json"):
        key = rec["case"]
        r = rec.get("radius", 1.)
        assert (key,r) not in results
        mat = np.array([[float(Fraction(x)) for x in row] for row in rows[key]["H"]])
        H, drive = mat[:,:10], mat[:,10:]
        W = base*r**(2*degree)
        # Minimum Euclidean norm in whitened coordinates by thin QR.
        Q, R = np.linalg.qr((H/np.sqrt(W)).T, mode="reduced")
        Y = Q @ np.linalg.solve(R.T,-drive)
        sigmas = np.linalg.svd(Y,compute_uv=False)
        P = Y/np.sqrt(W)[:,None]
        np.testing.assert_allclose(H@P, -drive, rtol=1e-11, atol=1e-12)
        np.testing.assert_allclose(P, rec["matrix"], rtol=3e-10, atol=2e-12)
        np.testing.assert_allclose(sigmas, [rec["sigma_max"],rec["sigma_min"]], rtol=1e-11)
        if r != 1:
            np.testing.assert_allclose(W, rec["metric_diag"], rtol=1e-14)
            np.testing.assert_allclose(P*r**degree[:,None], rec["surface_terms"],
                                       rtol=3e-10, atol=2e-12)
        results[key,r] = sigmas[-1]
    assert len(results)==24
    print("case      graded coefficient minima for 1, 0.1, 0.2, 0.3")
    for key in rows:
        print(key.ljust(9), *(f"{results[key,r]:.10g}" for r in (1,.1,.2,.3)))
    print("PASS 24 graded metrics and their two-column representatives")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    run()
