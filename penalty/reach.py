"""Bound the best attainable displacement over every axis direction.

Each support is recomputed from the rational input matrices. The model
uncertainty set and limits are identical to those in compass.py. The
optimizer in search.py is optional and used only to make new candidates.
"""
from fractions import Fraction as Q
import argparse
from itertools import combinations
from pathlib import Path
from paths import OUT, read, write
from rigorous import dot, exact, up_sqrt, outward, require
from compass import (cross, bracket, package, validate, record, INDEX, ARCH, LOCK,
                     T, S, B)

PROOF = OUT/"reach.json"


def radius_bounds(points):
    # Every supporting inequality is two-sided by central symmetry. Hence
    # two independent normals both give boundedness and ensure vertices.
    planes = [z["l"] for z in points]
    planes += [(-x, -y) for x, y in planes]
    vertices = set()
    for a, b in combinations(planes, 2):
        det = cross(a, b)
        if det:
            q = ((b[1]-a[1])/det, (a[0]-b[0])/det)
            if all(dot(n, q) <= 1 for n in planes):
                vertices.add(q)
    require(len(vertices) >= 4, "Unbounded region or invalid supports")
    norm2 = lambda v: dot(v, v)
    far = max(vertices, key=lambda v: (norm2(v), v[0], v[1]))
    feasible = max((z["u"][:2] for z in points), key=norm2)
    lo = 10*norm2(feasible)/up_sqrt(norm2(feasible))
    hi = 10*up_sqrt(norm2(far))
    require(0 < lo <= hi, "Bad radii")
    return lo, hi, far


def initial(p):
    doc = read(INDEX)
    pts = [validate(p, exact(ARCH/f"{i:03}.json")) for i in doc["ids"]]
    require(record(doc["ids"], pts) == doc, "Directional fan changed")
    return pts


def refine(p, points, source=PROOF, generate=False):
    require((T, S, B) == (Q(".06"), Q(".95"), Q("2.9")), "changed limits")
    target = exact(LOCK)["d"]
    g = bracket(points, target)
    x = dot(target, target)
    lo_t, hi_t = 10*x/up_sqrt(x)/g["hi"], 10*up_sqrt(x)/g["lo"]
    pts = list(points)
    for i in range(21):
        lower, upper, ray = radius_bounds(pts)
        print(i, "best length (mm)", outward(lower, False, 7), outward(upper, True, 7),
              "ratio", outward(lo_t/upper, False, 7), outward(hi_t/lower, True, 7), flush=True)
        if not i:
            candidates = [] if generate else exact(source)["additional"]
        if (generate and (upper-lower < Q("0.0005") or i == 20)) or (
                not generate and i == len(candidates)):
            break
        if generate:
            from search import suggest
            candidates.append(suggest(p["names"], [float(v) for v in ray], reserve=2e-6))
            write(source, dict(additional=candidates))
            item = exact(source)["additional"][i]
        else:
            item = candidates[i]
        # The ray proposal is immaterial to the bound. Recheck every witness.
        pts.append(validate(p, item))
    require(len(candidates) == len(pts)-len(points), "unused candidates")
    report = dict(best_lo_mm=outward(lower, False, 7), best_hi_mm=outward(upper, True, 7),
                  fraction_lo=outward(lo_t/upper, False, 7),
                  fraction_hi=outward(hi_t/lower, True, 7))
    if generate:
        write(source, dict(additional=candidates, bounds=report))
    else:
        require(read(source)["bounds"] == report, "best length mismatch")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--propose", type=Path, help="write new candidates to a new file")
    args = parser.parse_args()
    if args.propose and args.propose.exists():
        raise FileExistsError(args.propose)
    p = package()
    result = refine(p, initial(p), args.propose or PROOF, args.propose is not None)
    print("PASS all-angle length comparison", result)
