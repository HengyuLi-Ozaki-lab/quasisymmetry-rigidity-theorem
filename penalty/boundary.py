"""Rational audit of the signed n=3 design problem, including interior mixtures."""
from paths import OUT, read
from rigorous import Q, exact, require, dot, up_sqrt, outward
import compass
import envelope
import reverse
import reach
import window


def reflected(raw, d):
    """Compute an updated radius interval at the exact sign-reversed ray."""
    z = compass.validate(raw, exact(OUT/"reverse_radius.json"))
    pt = z["u"][:2]
    require(compass.cross(d,pt) == 0 and dot(d,pt)>0, "ray changed")
    n = up_sqrt(dot(pt,pt))
    lo = 10*dot(pt,pt)/n
    hi = 10*n/dot(pt,z["l"])
    require(Q("2.775") < lo <= hi < Q("2.785"), "reverse radius")
    print("reflected length (mm)",outward(lo,False,8),outward(hi,True,8))
    return lo,hi


def audit():
    p = exact(OUT/"fixed7.proof.json")
    m = exact(OUT/"flipped_all.proof.json")
    require(p["cap"] == m["cap"] == Q(29, 10), "peak budget")
    require(p["outer"] == Q(19, 20) and m["outer"] is None, "shell budget")
    require(p["d"][0] > 0 > p["d"][1] and m["d"] == [p["d"][0], -p["d"][1]], "target")
    require([(x["source"], x["sha256"]) for x in p["terms"]] ==
            [(x["source"], x["sha256"]) for x in m["terms"]], "mixtures")
    pos, neg = (envelope.run(tag) for tag in ("fixed7", "flipped_all"))
    require(Q(neg["lower"]) > 4*Q(pos["shaped_hi"][0]), "no fourfold separation")
    raw = compass.package()
    angles = compass.check(raw)
    require(angles["gate"] and Q(angles["worst_ratio_hi"]) < Q("1.00651"), "insufficient resolution")
    points = [compass.parse(z) for z in angles["inner"]]
    window.check(raw, points)
    report = reach.refine(raw, points)
    require(Q(".99071") < Q(report["fraction_lo"]) <= Q(report["fraction_hi"]) < Q(".99074"),
            "all-direction result")
    flip = reverse.run(raw)
    low, high = reflected(raw, m["d"])
    require(Q(flip["directional"]["all_angles_mm_lo"]) > Q("2.62"), "inradius")
    require(Q(flip["nominal_lo_mm"])/high > Q("3.65"), "orientation ratio")
    require(flip["gate_joint"] and flip["gate_individual"], "outer exclusion")
    print("PASS exact bounds, continuous peak, mixtures, maximum length and sign test")


if __name__ == "__main__":
    audit()
