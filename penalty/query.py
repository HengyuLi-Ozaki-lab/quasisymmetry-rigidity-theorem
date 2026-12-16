"""Test a signed axis target (mm) against the archived n=3 linear design limits.

The default uses the stored 48 directions after checking the file digests.
Use --verify to recompute their certificates from all seven input matrices.
"""
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
from compass import bracket, check, parse, INDEX, LOCK
from envelope import load_models
from paths import HERE, read, sha
from rigorous import exact, require, matched, labels, outward


def check_file(path):
    record = dict(line.split("  ",1)[::-1] for line in (HERE/"SHA256SUMS").read_text().splitlines())
    require(sha(path) == record[path.relative_to(HERE).as_posix()], "digest mismatch")


def assess(doc, a_R, a_Z):
    d = [Q(x)/10 for x in (a_R,a_Z)]
    q = bracket([parse(z) for z in doc["inner"]], d)
    require(q["lo"] <= q["hi"], "contradictory supports")
    status = "feasible" if q["hi"] <= 1 else "excluded" if q["lo"] > 1 else "unresolved"
    return d,q,status


def recover(d, q):
    """Shared shape and vertex translations in mm, preserving exact rationals."""
    require(q["hi"] <= 1, "no certified control for this query")
    cert = exact(LOCK)
    modes = labels(cert["modes"])
    free = [i for i,(_,m,_) in enumerate(modes) if m]
    shape = [Q(0)]*len(modes)
    for i,x in zip(free,q["y"],strict=True):
        shape[i] = x
    translations = {}
    for z,desc in zip(load_models(cert),cert["terms"],strict=True):
        require(labels(z["modes"])==modes,"boundary labels")
        u,i,j = matched(z["axis"],modes,shape,d)
        translations[desc["source"]] = [str(10*u[i]),str(10*u[j])]
    return dict(model="ITER01 n=3, linear mixtures, calibrated after mixing",
                limits=dict(core_mT="0.60",outer_mT="9.50",peak_mm="29"),
                axis_RZ_mm=[str(10*z) for z in d], free_modes=[modes[i] for i in free],
                common_shape_mm=[str(10*x) for x in q["y"]],
                translation_RZ_mm_at_vertices=translations,
                note="For an interior mixture, solve the two axis equations again.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("a_R", type=Q, help="radial cosine amplitude in mm")
    p.add_argument("a_Z", type=Q, help="vertical sine amplitude in mm")
    p.add_argument("--verify",action="store_true",help="recheck the entire 48-ray fan")
    p.add_argument("--export",type=Path,help="new JSON file for feasible targets only")
    args=p.parse_args()
    check_file(INDEX)
    check_file(LOCK)
    doc=check() if args.verify else read(INDEX)
    require(doc["proof_sha256"]==sha(LOCK),"axis certificate mismatch")
    d,q,status=assess(doc,args.a_R,args.a_Z)
    print("Linear model only. Bounds on the common multiplier of all three limits")
    print(outward(q["lo"],False,7), outward(q["hi"],True,7), status)
    if args.export:
        if status != "feasible":
            p.error("The 48-ray bounds give no certified shape for this target")
        result=recover(d,q)
        with args.export.open("x",encoding="utf-8") as stream:
            json.dump(result,stream,indent=2)
            stream.write("\n")


if __name__=="__main__":
    main()
