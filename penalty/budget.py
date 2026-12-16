"""Evaluate the conditional lower bound in Supplementary Sec. S9 using rational arithmetic."""
import argparse
from fractions import Fraction as Q
from paths import OUT, read
from rigorous import require, outward


def bound(k, chi, inner_uT):
    """Relative to the nominal anchored fit at an unknown scale. Input field in microtesla."""
    k, chi, inner_uT = map(Q, (k, chi, inner_uT))
    require(k >= 1 and min(chi, inner_uT) >= 0, "need k >= 1 and nonnegative error bounds")
    folder = OUT / "annulus"
    b = Q(read(folder/"in06.json")["B_axis_T"]) * 10**6
    rows = read(folder/"edge.json")["rows"] + read(folder/"anchor_cover.json")["rows"][1:]
    left = Q(19,11)
    costs = []
    for cell in rows:
        require(left == Q(cell["left"]), "missing or overlapping interval")
        right = cell["right"]
        left = Q(right) if right != "infinity" else None
        require(left is None or left > Q(cell["left"]), "empty interval")
        v, x, c, h, j = (Q(cell[key]) for key in
                 ("invisible_lo","fit_hi","chi_hi","inner_hi","rms_hi"))
        require(min(v,x,h,j) > 0 and c >= 0, "invalid dual weights")
        costs.append(max(Q(0), (b*(v-k*x-chi*c)-h*inner_uT)/j))
    require(left is None and len(costs) == 147, "incomplete cover")
    return min(costs)


def simple(chi, inner_uT):
    """Conservative intercept formula for k = 2 before rounding in the article."""
    chi, inner_uT = map(Q, (chi,inner_uT))
    require(min(chi,inner_uT) >= 0, "negative error")
    return Q(".637479")*max(Q(0), 1-chi/Q("1.12107")-inner_uT/Q("14.42897"))


def displayed(chi, inner_uT):
    """The more coarsely rounded inequality in Supplementary Sec. S9."""
    chi, inner_uT = map(Q, (chi, inner_uT))
    require(min(chi,inner_uT) >= 0, "negative error")
    return Q(".637")*max(Q(0), 1-chi/Q("1.12")-inner_uT/Q("14.4"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--k", type=Q, required=True)
    parser.add_argument("--chi", type=Q, required=True)
    parser.add_argument("--inner-uT", type=Q, required=True)
    a = parser.parse_args()
    lo = bound(a.k, a.chi, a.inner_uT)
    print("Conditional core RMS lower bound (uT)", outward(lo, False, 15))
    if a.k == 2:
        print("Before rounding for display (uT)", outward(simple(a.chi, a.inner_uT), False, 15))
        print("Paper formula (uT)", outward(displayed(a.chi, a.inner_uT), False, 15))
    print("A zero lower bound is inconclusive.")
