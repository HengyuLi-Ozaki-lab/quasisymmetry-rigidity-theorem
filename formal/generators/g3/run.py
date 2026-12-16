"""Regenerate the large A4 and W4* sources from a private copy of the input scripts."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
CLEAN = HERE.parents[1] / "clean"
LIMIT = 262144
# Commands are the original writers, not their --check modes.  In particular
# the five PinBez tables and both PinRaw lists must be generated from scratch.
LEFT_SHA = "3adfbd0d83e89e80447d0855338e6632df647dfeffccacf568132feb693468a3"
JOBS = (
    ("A3", "PinCompute.py", "--write"),
    ("A4", "PinBez.py", "--write"),
    ("A4", "PinGenerate4.py", "--write"),
    ("A55", "LeftGen55.py"),
    ("W4a", "GenW4a.py"),
    ("W4h", "Emit.py"),
    ("W4h", "Rows.py"),
    ("W4h", "Chunk.py", "Raw", "Rows"),
    ("W4m", "Gen4m.py"),
    ("W4o", "Gen4o.py"),
)


def targets():
    graph = json.loads((CLEAN / "graph.json").read_bytes())
    chosen = {}
    for name, row in graph.items():
        source = PurePosixPath(row["source"])
        if source.parts[:2] != ("lean", "integration"):
            continue
        part = source.parts[2]
        if part != "A4" and not part.startswith("W4"):
            continue
        ref = CLEAN / "src" / Path(*name.split(".")).with_suffix(".lean")
        if ref.stat().st_size >= LIMIT:
            if source.name != ref.name or ".." in source.parts:
                raise ValueError(f"unexpected source {source} for {name}")
            chosen[name] = (source, ref, row["sha256"])
    if len(chosen) != 10:
        raise ValueError(f"A197 scope changed: {sorted(chosen)}")
    return chosen


def peak():
    try:
        import resource
    except ImportError:
        return "unknown"
    rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    return f"{rss / (1048576 if sys.platform == 'darwin' else 1024):.1f} MiB"


def regenerate(root):
    # No pre-existing output, project-wide PYTHONPATH, Lean call or parallel job.
    manifest = (HERE / "inputs.sha256").read_text(encoding="utf-8").splitlines()
    for row in manifest:
        digest, filename = row.split("  ", 1)
        rel = PurePosixPath(filename)
        if rel.is_absolute() or ".." in rel.parts or rel.suffix not in (".txt", ".py"):
            raise ValueError(f"unexpected input {rel}")
        data = (HERE / "inputs" / rel).read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"input digest mismatch: {rel}")
        dest = root / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
    print(f"INPUTS {len(manifest)} verified", flush=True)
    tree = root / "lean/integration"
    for part in ("W4m", "W4o"):
        # The original headers for these two writers are identical to W4h's.
        shutil.copyfile(tree / "W4h/Header.txt", tree / part / "Header.txt")
    env = os.environ.copy()
    for k in ("PYTHONPATH", "PYTHONOPTIMIZE", "PYTHONSAFEPATH", "PYTHONPYCACHEPREFIX"):
        env.pop(k, None)
    env.update(TMPDIR=str(root), TMP=str(root), TEMP=str(root), PYTHONHASHSEED="0",
               SYMPY_GROUND_TYPES="python",
               OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", MKL_NUM_THREADS="1",
               VECLIB_MAXIMUM_THREADS="1", NUMEXPR_NUM_THREADS="1")
    for part, *argv in JOBS:
        print(f"[{part}] $ python -B -X utf8 -u", *argv, flush=True)
        start = time.monotonic()
        child = subprocess.run([sys.executable, "-B", "-X", "utf8", "-u", *argv],
                               cwd=tree / part, env=env,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if child.returncode:
            print(child.stdout.decode("utf-8", errors="replace"), flush=True)
        print(f"exit={child.returncode} elapsed={time.monotonic()-start:.2f}s "
              f"children_peak={peak()}", flush=True)
        child.check_returncode()
        if part == "A55":
            left = hashlib.sha256((tree / "A55/LeftData.json").read_bytes()).hexdigest()
            if left != LEFT_SHA:
                raise ValueError(f"A55/LeftData.json digest mismatch: {left}")
            print("INTERMEDIATE", left, "A55/LeftData.json", flush=True)


def main():
    from sympy import __version__ as sympy_version
    print("Command: python -B run.py", flush=True)
    print("UTC", datetime.now(timezone.utc).isoformat(), flush=True)
    print("Python", sys.version.replace("\n", " "), "SymPy", sympy_version, "ground=python", flush=True)
    chosen = targets()
    start = time.monotonic()
    matched = 0
    with tempfile.TemporaryDirectory(prefix=".g3-", dir=HERE) as tmp:
        root = Path(tmp) / "work"
        regenerate(root)
        for name, (source, ref, expected) in sorted(chosen.items()):
            got = (root / source).read_bytes()
            original = ref.read_bytes()
            digest = hashlib.sha256(got).hexdigest()
            if got != original or digest != expected:
                print("MISMATCH", name, "generated", digest, "graph", expected,
                      "clean", hashlib.sha256(original).hexdigest())
                continue
            matched += 1
            print("MATCH", digest, name, flush=True)
    print(f"RESULT {matched}/{len(chosen)} elapsed={time.monotonic()-start:.2f}s")
    return int(matched != len(chosen))


if __name__ == "__main__":
    sys.exit(main())
