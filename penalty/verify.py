"""Offline reproduction of the paper from the archived inputs."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
QUICK = ["witness/poles", "graded", "rule_proof", "direction", "direction_reference",
         "local_bounds", "spectra", "spectra_reference", "finite", "finite_reference", "reach_reference",
         "figure_data", "tube", "tube_reference"]
FULL = ["boundary", "exact_cylinder", "endpoints", "endpoint_reference", "geometry_bound",
        "annulus_rates", "analytic_price", "analytic_cover", "analytic_joint",
        "anchored", "anchor_cover", "anchor_edge", "ablation", "analytic_reference",
        "joint_reference", "anchor_reference", "anchor_audit", "ablation_reference"]


def check_manifest():
    records = {}
    for line in (ROOT/"SHA256SUMS").read_text().splitlines():
        h, p = line.split("  ", 1)
        if p in records or not (ROOT/p).resolve().is_relative_to(ROOT):
            raise ValueError(p)
        records[p] = h
    paths = set()
    for p in ROOT.rglob("*"):
        rel = p.relative_to(ROOT)
        if any(a.startswith(".") or a == "__pycache__" for a in rel.parts):
            continue
        if p.is_symlink():
            raise ValueError(f"Unexpected symlink {rel}")
        if p.is_file() and rel.as_posix() not in {"SHA256SUMS", "REPLAY.txt"}:
            paths.add(rel.as_posix())
    if set(records) != paths or not paths:
        raise ValueError(f"Unlisted or missing data/code {set(records) ^ paths}")
    for name, digest in records.items():
        if hashlib.sha256((ROOT/name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"Checksum failed for {name}")
    print(f"PASS {len(records)} file digests", flush=True)


def run(cmd):
    env = dict(os.environ, OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="2",
               VECLIB_MAXIMUM_THREADS="1", MKL_NUM_THREADS="1", PYTHONOPTIMIZE="",
               PYTHONDONTWRITEBYTECODE="1")
    print("\n>>> python -B", *cmd, flush=True)
    subprocess.run([sys.executable, "-B", *cmd], cwd=ROOT, env=env, check=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required. Run without -O.")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--all", action="store_true", help="Add exact boundary and endpoint checks and analytic comparisons")
    args = cli.parse_args()
    check_manifest()
    run(["-m", "unittest", "discover", "-s", "checks", "-v"])
    for name in QUICK + (FULL if args.all else []):
        run([name + ".py"])
    check_manifest()
    print("PASS full reproduction" if args.all else "PASS quick checks")
