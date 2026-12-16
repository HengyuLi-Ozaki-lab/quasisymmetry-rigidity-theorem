"""Offline reproduction of the paper from the archived inputs."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
QUICK = ["witness/poles", "graded", "spectra", "spectra_reference", "tube", "tube_reference"]
FULL = ["exact_cylinder", "endpoints", "endpoint_reference", "geometry_bound",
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
    paths = {str(p.relative_to(ROOT).as_posix()) for p in ROOT.rglob("*")
             if p.is_file() and (p.suffix in {".py", ".npz", ".json", ".tex", ".sh"} or p.name == "requirements.txt") and
             not any(part.startswith(".") for part in p.relative_to(ROOT).parts)}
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
    cli.add_argument("--all", action="store_true", help="Add endpoint and analytic calculations")
    args = cli.parse_args()
    check_manifest()
    run(["-m", "unittest", "discover", "-s", "checks", "-v"])
    for name in QUICK + (FULL if args.all else []):
        run([name + ".py"])
    check_manifest()
    print("PASS full reproduction" if args.all else "PASS quick checks")
