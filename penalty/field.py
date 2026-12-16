"""Double angle RMS, radial quadrature, and conversion of Boozer conventions."""
import numpy as np
from scipy.interpolate import CubicSpline

RADII = np.concatenate((np.arange(2, 41, 2), np.arange(45, 96, 5))) / 100.
CORE = np.arange(8, 31, 2) / 100.
SHELL = np.concatenate((np.arange(30, 41, 2), np.arange(45, 96, 5))) / 100.
MS = np.arange(-8, 9)


def radial_weights(rho):
    s = np.asarray(rho, float)**2
    if s.ndim != 1 or len(s) < 2 or not np.all(np.diff(s) > 0) or np.min(rho) <= 0 or np.max(rho) > 1:
        raise ValueError("Require at least two distinct positive increasing flux radii <= 1")
    return np.diff(np.r_[s[0], (s[1:]+s[:-1])/2, s[-1]]) / (s[-1]-s[0])


def selected(all_rho, subset):
    mask = np.isclose(np.asarray(subset)[:, None], np.asarray(all_rho), rtol=0., atol=1e-12)
    if not (mask.sum(axis=1) == 1).all():
        raise ValueError("Missing or duplicate radius")
    return mask.argmax(axis=1)


def weighted_matrix(tensor, rhos, ms, subset):
    """Input is (rho, real m, control), Tesla/metre. Output norm is angular and flux RMS."""
    w = np.sqrt(radial_weights(subset)[:, None] * np.where(np.asarray(ms) == 0, .5, .25))
    return (np.asarray(tensor)[selected(rhos, subset)] * w[:, :, None]).reshape(w.size, -1)


def interpolated(s, xm, b, rho, method="regular"):
    """b is (surface, mode). Interpolate inside the half-grid, with optional regular factors."""
    target = np.array(rho)**2
    if min(target) < min(s)-1e-14 or max(target) > max(s)+1e-14:
        raise ValueError("No extrapolation of half-grid spectra")
    if method == "linear":
        idx = np.searchsorted(s, target).clip(1, len(s)-1)
        a = ((target-s[idx-1])/(s[idx]-s[idx-1]))[:, None]
        return b[idx-1]*(1-a)+b[idx]*a
    if method not in ("regular", "cubic"):
        raise ValueError(method)
    # Never divide a noisy high-m channel by a very high power.
    p = np.minimum(xm, 3) / 2 if method == "regular" else np.zeros(len(xm))
    values = b / s[:, None]**p
    return CubicSpline(s, values, axis=0)(target) * target[:, None]**p


def real_sector(xm, xn, b, nfp=3, ms=MS):
    """Cos(m u-N v) with u=-theta into real clockwise labels. b is (surface, mode)."""
    loc = {(int(m), int(n)): j for j, (m, n) in enumerate(zip(xm, xn, strict=True))}
    out = []
    for m in ms:
        plus = b[:, loc[abs(m), nfp]]
        if m:
            minus = b[:, loc[abs(m), -nfp]]
            plus = minus + np.sign(m) * plus
        out.append(plus)
    return np.column_stack(out)


def flux_rms(per_radius, rho, interval):
    ii = selected(rho, interval)
    return float(np.sqrt(radial_weights(interval) @ np.array(per_radius)[ii]**2))
