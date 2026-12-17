"""Reconstruct and check every data series used in the four vector figures."""
from fractions import Fraction as F
import sys
import numpy as np
from paths import HERE, OUT, DATA, read
from field import interpolated, real_sector
from direction import rows, metric, penalty, asymptotic

FILES = DATA/"figures"
SOLUTIONS = ("blind301/shaped", "core301/shaped", "shell301/shaped",
             "blind801/rigid", "blind801/shaped", "check801/shaped")


def spectra(cases):
    grid = None
    values = []
    for case in cases:
        path = OUT/case
        rho = np.asarray(read(path/"summary.json")["rhos"])
        if grid is None:
            grid = rho
        np.testing.assert_array_equal(grid, rho)
        with np.load(path/"field.npz", allow_pickle=False) as z:
            b = interpolated(z["s"], z["xm"], z["b"], rho)
            values.append(1000*np.linalg.norm(b[:, z["xn"] != 0], axis=1)/np.sqrt(2))
    return np.vstack([grid, *values]).T


def current():
    values = []
    for case in SOLUTIONS[3:]:
        v = read(OUT/case/"resonance.json")["aligned"]
        r = np.sqrt(v["s"])
        if not values:
            values.append(r)
        np.testing.assert_allclose(r, values[0])
        values.append(np.asarray(v["profile_Am2"])*1.e-3)
    return np.vstack(values).T[(r>=.3) & (r<=.95)]


def signed():
    path = OUT/"blind801/shaped"
    r = np.arange(6, 31, 2)/100
    with np.load(path/"field.npz", allow_pickle=False) as z:
        b = interpolated(z["s"], z["xm"], z["b"], r)
        f = real_sector(z["xm"], z["xn"], b, ms=[0, 1, 2, 3])
    return np.column_stack((r, 1.e6*f))


def comparisons():
    ref = read(OUT/"annulus/kernel.json")["prices"]
    added = read(OUT/"annulus/anchors.json")["records"]
    ratios = []
    for k in ("5/2", "4", "8"):
        sample = ref[f"P_{k}"]
        z = float(sample["invisible"][0])/float(sample["fit"][0])
        ratios.append([float(F(k)), z, *(float(added[f"{label}_{k}"]["ratio"][0])
                                        for label in ("04", "06", "both"))])
    return np.array(ratios)


def series():
    t, c2, c3 = asymptotic(rows())
    d = np.asarray(read(OUT/"fixed7.proof.json")["d"])
    np.testing.assert_allclose(d, t, atol=1e-14, rtol=0)
    angles = np.linspace(0, 120, 301)
    x = np.cos(np.deg2rad(3*angles))*d[0]*10
    y = np.sin(np.deg2rad(3*angles))*d[1]*10
    yield "axis", "phi_deg,delta_R_mm,delta_Z_minus_mm,delta_Z_plus_mm", np.column_stack((angles, x, y, -y))
    local = []
    z = rows()
    for r in np.geomspace(.005, .125, 181):
        q = metric(z, r)
        local.append([r, penalty(q, t), penalty(q, t*[1, -1])])
    yield "local", "R,minimum_per_A_minus,minimum_per_A_plus", np.asarray(local)
    inner = read(OUT/"compass.json")["inner"]
    axes = np.array([[float(F(v)) for v in w["u"][:2]] for w in inner]) * 10
    yield "region", "a_R_mm,a_Z_mm", np.vstack((axes, -axes, axes[0]))
    yield "field301", "rho,minus_mT,plus_core_mT,plus_outer_mT", spectra(SOLUTIONS[:3])
    yield "field801", "rho,translation_mT,shaped_mT,current_limited_mT", spectra(SOLUTIONS[3:])
    yield "current801", "rho,translation_kAm2,shaped_kAm2,current_limited_kAm2", current()
    yield "signals", "rho,m0_uT,m1cos_uT,m2cos_uT,m3cos_uT", signed()
    yield "anchor", "lambda,no_inner,at_04,at_06,at_both", comparisons()


def check(write=False):
    names = set()
    for name, header, x in series():
        path = FILES/(name+".csv")
        names.add(path)
        if write:
            np.savetxt(path, x, header=header, fmt="%.12e", delimiter=",", comments="")
        if path.read_text().splitlines()[0] != header:
            raise ValueError(name)
        saved = np.loadtxt(path, delimiter=",", skiprows=1)
        np.testing.assert_allclose(x, saved, rtol=1.e-10, atol=1.e-11)
        print(name, "PASS", *saved.shape)
    if names != set(FILES.glob("*.csv")):
        raise ValueError("unexpected figure inputs")


if __name__ == "__main__":
    check(write=sys.argv[1:] == ["--write"])
