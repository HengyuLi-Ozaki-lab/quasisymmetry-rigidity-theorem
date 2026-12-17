"""Independent numerical check of the all-direction reachable length.

Read only the numerical responses, directions and proposed control/support
weights. Use polarization by evaluating mixture sums, physical trigonometric
matrices, and the inradius of the polar hull. No primary code imports.
This calculation checks the result numerically. Rational proofs are in reach.py.
"""
import itertools
import json
from pathlib import Path
import numpy as np
from scipy.spatial import ConvexHull

ROOT = Path(__file__).resolve().parent
RES = ROOT/"results"


def load(p):
    return json.loads(p.read_text())


def matrices():
    cases = [RES/f"{k}.json" for k in ("vm601", "vm401", "vm201", "jvp22")]
    cases.extend(ROOT/f"data/e4_response_n3_M{i}.json" for i in (18, 14, 10))
    axis, core, outer = [], [], []
    modes = load(cases[0])["modes"]
    for path in cases:
        a = load(path)
        assert a["modes"] == modes and a["ms"] == list(range(-8, 9))
        axis.append(a["axis"])
        for band, grid in ((core, list(range(8, 31, 2))),
                           (outer, list(range(30, 41, 2))+list(range(45, 96, 5)))):
            s = (np.asarray(grid)/100)**2
            w = np.diff(s)/(s[-1]-s[0])/2
            d = np.r_[w, 0] + np.r_[0, w]
            idx = [np.argmin(abs(np.asarray(a["rhos"])-r/100)) for r in grid]
            amp = np.full(17, .5)
            amp[8] = 1/np.sqrt(2.)
            b = np.array(a["B1"])[idx] * amp[None,:,None] * np.sqrt(d[:,None,None])
            band.append(b.reshape(-1, 26))
    return modes, np.array(axis), np.array(core), np.array(outer)


def angle_matrix(modes, theta):
    theta = np.atleast_1d(theta)
    w = np.zeros((len(theta), 2, 2, len(modes)))
    for k, (tag, m, n) in enumerate(modes):
        w[:,int(tag == "Z"),int(n < 0),k] = np.cos(m*theta) if m >= 0 else np.sin(-m*theta)
    return w


def support(modes, params):
    # Independent conversion from the half-angle data.
    t, a, b = 2*np.arctan2(params[1::2], params[0::2])
    mat = angle_matrix(modes, t)[0]
    return np.einsum("i,ijk,j->k", [np.cos(a), np.sin(a)], mat, [np.cos(b), np.sin(b)])


def plane(modes, lifts, y, g, proof):
    coeff = np.r_[proof["d"], proof["y"]]
    total = 0.
    v = np.zeros(26)
    for j, p in enumerate(proof["dual"]):
        u = np.zeros(26)
        for field, mass, budget in [(y[j], p["alpha"], .060), (g[j], p["eta"], .95)]:
            if mass:
                w = field @ lifts[j] @ coeff
                u += mass*(w @ field)/np.linalg.norm(w)
                total += mass*budget
        for weight, params in p["atoms"]:
            u += weight*support(modes, params)
            total += weight*2.9
        v += u @ lifts[j]
    return v[:2]/(total+5.8*np.linalg.norm(v[2:]))


def all_points():
    modes, c, y, g = matrices()
    proof = load(RES/"fixed7.proof.json")
    goal = np.array(proof["d"])
    trim = [i for i, m in enumerate(modes) if not m[1]]
    free = [i for i in range(26) if i not in trim]
    paths = [RES/f"compass/{j:03}.json" for j in load(RES/"compass.json")["ids"]]
    stack = list(map(load, paths))+load(RES/"reach.json")["additional"]
    u = np.stack([np.r_[z["d"], z["y"]] for z in stack]).T
    lifts = []
    cache = {}
    for size in (1,2,3):
        for comb in itertools.combinations_with_replacement(range(7),size):
            sub = list(comb)
            a = c[sub].sum(0)
            m = np.zeros((26,26))
            m[free, 2:] = np.eye(24)
            m[trim] = np.linalg.solve(a[:,trim], np.column_stack((size*np.eye(2),-a[:,free])))
            if size == 1:
                lifts.append(m)
            x = m @ u
            det = np.linalg.det(a[:,trim])
            cache[comb] = (det, det*x, det*size,
                           det*(y[sub].sum(0)@x), det*(g[sub].sum(0)@x))
    normals = np.array([plane(modes, lifts, y, g, z) for z in stack])
    # Degree two and three homogeneous products via finite differences.
    pairs = []
    field = np.zeros((2, u.shape[1]))
    for key in cache:
        if len(key) == 2:
            i,j = key
            def coef(m):
                return cache[key][m]-cache[i,][m]-cache[j,][m]
            assert coef(0)>0
            pairs.append(coef(1)/coef(0))
        if len(key) == 3:
            i,j,k = key
            def coef(m):
                return (cache[key][m]-cache[i,j][m]-cache[i,k][m]-cache[j,k][m]
                        +cache[i,][m]+cache[j,][m]+cache[k,][m])
            assert coef(2)>0
            for q in (0,1):
                field[q] = np.maximum(field[q], np.linalg.norm(coef(q+3)/coef(2), axis=0))
    # A dense angular numerical check on all pair numerators.
    # Only two entries in a displacement matrix change under translation.
    theta = np.linspace(0, np.pi, 8193)
    trig = angle_matrix(modes, theta)
    for k in range(len(stack)):
        q = (trig@pairs[0][:,k]).transpose(1,2,0)
        for pt in pairs:
            a = q[0,0]+(pt-pairs[0])[trim[0],k]
            d = q[1,1]+(pt-pairs[0])[trim[1],k]
            b,e = q[0,1],q[1,0]
            v = a*a+b*b+e*e+d*d
            sq = .5*(v+np.sqrt(np.maximum(0, v*v-4*(a*d-b*e)**2)))
            assert max(sq) < 2.9**2
    scale = np.minimum(1., np.minimum(.06/field[0], .95/field[1]))
    feasible = (u[:2]*scale).T
    return goal/np.linalg.norm(goal), np.r_[feasible,-feasible], np.r_[normals,-normals]


def run():
    goal, inner, normals = all_points()
    # By polarity, the outer radius equals the reciprocal distance of the
    # nearest facet of the convex hull of the signed dual planes' normals.
    edges = ConvexHull(inner).equations
    lower = 10*np.max(np.linalg.norm(inner, axis=1))
    upper = 10/min(-ConvexHull(normals).equations[:,2])
    nominal_lo = 10/np.max((edges[:,:2] @ goal)/(-edges[:,2]))
    nominal_hi = 10/np.max(normals @ goal)
    result = [lower, upper, nominal_lo/upper, nominal_hi/lower]
    print("length (mm), fraction", *result)
    certificate = load(RES/"reach.json")["bounds"]
    wanted = [float(certificate[k]) for k in
              ("best_lo_mm","best_hi_mm","fraction_lo","fraction_hi")]
    np.testing.assert_allclose(result, wanted, rtol=0., atol=2e-7)
    print("PASS independent numerical all-direction comparison")


if __name__ == "__main__":
    run()
