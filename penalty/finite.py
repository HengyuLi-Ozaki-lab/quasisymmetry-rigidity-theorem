"""Compare finite inputs and give a separating observable for the 801-grid spectra.

These checks concern archived records. They do not solve MHD or bound solver error.
"""
from envelope import load_models, weights
from paths import DATA, OUT
from rigorous import Q, ZERO, exact, dot, up_sqrt, require, continuous, outward, CORE100


def gap(matrices, summary):
    """Exact separation in microtesla for a *known* control. No refit."""
    f = summary["final"]
    x = f["x_m"]
    ms = list(range(-8, 9))
    z = summary["B1_T"]
    require(summary["ms"] == ms, "observable")
    w = weights(CORE100)

    def locate(record, i):
        hits = [j for j, v in enumerate(record["rhos"]) if abs(v-i/Q(100)) < Q("1e-12")]
        require(len(hits) == 1, "flux coordinate")
        return hits[0]

    rows = []
    for matrix in matrices:
        require(matrix["ms"] == ms, "linear channels")
        r = []
        for i in CORE100:
            observed = z[locate(summary, i)]
            model = matrix["B1"][locate(matrix, i)]
            r.extend((u-dot(v, x))*10**6 for u, v in zip(observed, model, strict=True))
        rows.append(r)
    support = [a*b for a, b in zip(rows[0], w, strict=True)]
    sq = dot(support, rows[0])
    # Projection onto the closed convex hull is attained by vertex 0.
    require(sq > 0 and all(dot(support, q) >= sq for q in rows), "normal cone")
    high = up_sqrt(sq)
    return Q(outward(sq/high, False, 6)), Q(outward(high, True, 6))


def shape(record, modes):
    """Recover the n=3 real boundary basis from VMEC cosine and sine inputs."""
    r = {(t["m"], t["n"]): t["value"] for t in record["rbc"]}
    z = {(t["m"], t["n"]): t["value"] for t in record["zbs"]}
    require(len(r)==len(record["rbc"]) and len(z)==len(record["zbs"]), "duplicated mode")
    for aa in (r, z):
        require(all(j == 0 or (abs(j) == 1 and m <= 6) or (j == 2 and m == 0)
                    or not v for (m, j), v in aa.items()), "unexpected harmonics")
    out = []
    for label, k, _ in modes:
        c = r if label == "R" else z
        u, v = c.get((abs(k), 1), ZERO), c.get((abs(k), -1), ZERO)
        if label == "R":
            out.append(u+v if k >= 0 else v-u)
        else:
            out.append(v-u if k >= 0 else -u-v)
    return out, r[0, 0], r.get((0, 2), ZERO), -z.get((0, 2), ZERO)


def records():
    cert = exact(OUT/"fixed7.proof.json")
    matrices = load_models(cert)
    free = [i for i, (_, m, _) in enumerate(cert["modes"]) if m]
    r0 = exact(DATA/"normalization.json")["R_ax"]
    common = {}
    origin = {}
    for name in ["blind301", "core301", "shell301", "blind801", "check801"]:
        for arm in (["rigid", "shaped"] if name.startswith("blind") else ["shaped"]):
            root = OUT/name/arm
            rec = exact(root/"summary.json")
            f = rec["final"]
            grid = f["config"]["ns"]
            inp = exact(root/"input.json")
            same = {k: v for k, v in inp.items() if k not in ("zbs", "rbc")}
            for comp in ("rbc","zbs"):
                same[comp] = {v["m"]:v["value"] for v in inp[comp] if v["n"] == 0 and v["m"] != 0}
            require(f["config"]["ns"] == inp["ns_array"][-1] and inp["nfp"] == 3, "grid mismatch")
            require(same == common.setdefault(grid, same), "unequal global inputs")
            x, base, c, s = shape(inp, cert["modes"])
            tol = Q("5e-14")
            require(max(abs(i-j) for i, j in zip(x, f["x_m"], strict=True)) < tol, "boundary mismatch")
            avg, w, v = f["trim_m"]
            require(abs(c-w)+abs(s-v) < tol, "second harmonic")
            require(abs(base-avg-origin.setdefault(grid, base-avg)) < tol, "reference radius")
            # Use a larger rounded cap. Validate it on the whole angular torus.
            cap = Q("0.030") if arm == "shaped" else Q("0.015")
            continuous(x, cert["modes"], cap-abs(avg)-max(abs(w), abs(v))-3*tol)
            if arm == "rigid":
                target = [ZERO]*24
            elif name == "core301":
                target = [exact(OUT/"flipped_all.proof.json")["x"][j] for j in free]
            elif name == "shell301":
                target = exact(OUT/"handedness/all.json")["y"]
            elif name == "check801":
                target = None  # Separate current-constrained trial.
            else:
                target = [cert["x"][j] for j in free]
            if target is not None:
                require(max(abs(x[j]-y/100) for j, y in zip(free, target, strict=True)) < tol,
                        "shape changed in calibration")
            a, b = (v/100 for v in cert["d"])
            if name in ("core301", "shell301"):
                b = -b
            require(abs(a-rec["target_m"][0])+abs(b-rec["target_m"][1]) < tol, "axis target")
            require(f["n_axis"] == [0, 3, 6, 9, 12], "stored axis resolution")
            error = sum(max(abs(i-u), abs(j-v)) for i, j, u, v in
                        zip(f["axis_cos_m"], f["axis_sin_m"], [r0, a, 0, 0, 0],
                            [0, b, 0, 0, 0], strict=True))
            require(error < Q("1e-6"), "axis control")
            print(name, arm, "axis error <=", outward(10**6*error, True, 5), "um")
            if name == "blind801":
                low, high = gap(matrices, rec)
                print(arm, "distance to all mixtures (uT)", float(low), float(high))
                require(low > (78 if arm == "shaped" else 201), "unexpected distance")
    print("PASS fixed profiles, signed controls, surface displacement and response exclusion")


if __name__ == "__main__":
    records()
