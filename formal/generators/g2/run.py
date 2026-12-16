#!/usr/bin/env python3
"""PAPER only. Regenerate W2 large sources from the archived generators and inputs."""
from __future__ import annotations

from collections import Counter
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path, PurePosixPath
from tempfile import TemporaryDirectory
import json
import os
import platform
import re
import shlex
import shutil
import subprocess
import sys
import time

try:
    import resource
except ImportError:
    resource = None

HERE = Path(__file__).resolve().parent
CLEAN = HERE.parents[1] / "clean"
FLOOR = 262144
INPUTS = "2261cedb13e5f16e95477cf1c994aadf5da3225b4a2126d3344d70da52ea0638"
EXPECTED = "c0a560c5643eceb644d490cef00fd0cb0b0b7c2beea20775bcb7436b9ab56348"


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def copy_inputs(work, graph):
    manifest = HERE / "inputs.sha256"
    require(digest(manifest) == INPUTS, "changed input manifest")
    files = set()
    total = 0
    lean_count = 0
    for row in manifest.read_text(encoding="utf-8").splitlines():
        expected, key = row.split("  ", 1)
        name = PurePosixPath(key)
        require(not name.is_absolute() and ".." not in name.parts and key not in files, key)
        source = HERE / "inputs" / key
        require(source.is_file() and not source.is_symlink(), key)
        require(source.resolve().is_relative_to(HERE / "inputs"), key)
        require(digest(source) == expected, "input mismatch " + key)
        if source.suffix == ".lean":
            require(source.stat().st_size < FLOOR, "large Lean input " + key)
            meta = graph[source.stem]
            require(meta["source"] == "lean/integration/" + key and meta["sha256"] == expected,
                    "unexpected Lean input in graph " + key)
            require(source.read_bytes() == (CLEAN / "src" / source.name).read_bytes(),
                    "Lean input differs from clean source " + key)
            lean_count += 1
        dest = work / key
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, dest)
        require(digest(dest) == expected, "copy mismatch " + key)
        total += dest.stat().st_size
        files.add(key)
    print("INPUTS", len(files), total, "bytes", INPUTS, flush=True)
    print("LEAN_INPUTS", lean_count, "short inputs checked against graph and clean sources")
    # The W2o adapter redirects the W1t prototype to head2o.json before exec.
    prototype = (work / "W1t/encode.py").read_text(encoding="utf-8")
    require(prototype.count("here.parents[2]/'experiments/review13/lean_review/fused.json'") == 1,
            "unexpected prototype layout")
    (work / "W2o/pending").mkdir()
    (work / "W1u/pending").mkdir()


def selection(graph):
    targets = {}
    for name, meta in graph.items():
        source = PurePosixPath(meta["source"])
        if not source.parent.name.startswith("W2"):
            continue
        require(source.parts[:2] == ("lean", "integration") and len(source.parts) == 4, name)
        require(name.isidentifier() and source.name == name + ".lean", name)
        ref = CLEAN / "src" / source.name
        if ref.stat().st_size >= FLOOR:
            targets[name] = (source.parent.name, meta["sha256"])
    proof = "".join(f"{name} {targets[name][1]}\n" for name in sorted(targets))
    require(len(targets) == 27 and sha256(proof.encode()).hexdigest() == EXPECTED,
            "changed W2 selection or SHA-256 list")
    print("SELECT", len(targets), dict(sorted(Counter(d for d, _ in targets.values()).items())))
    return targets


def peak():
    if resource is None or sys.platform not in ("darwin", "linux"):
        return "n/a"
    size = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    return str(size if sys.platform == "darwin" else size * 1024)


def generate(work, stage, *args):
    # These original programs use relative paths and a few sibling Python modules.
    env = {k: v for k, v in os.environ.items() if not k.startswith("PYTHON")}
    env.update(PYTHONHASHSEED="0", PYTHONUTF8="1", PYTHONDONTWRITEBYTECODE="1",
               OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1",
               VECLIB_MAXIMUM_THREADS="1", NUMEXPR_NUM_THREADS="1",
               TMPDIR=str(work), TEMP=str(work), TMP=str(work))
    cmd = [sys.executable, "-B", "-S", *args]
    print("RUN", stage, shlex.join(cmd), flush=True)
    start = time.monotonic()
    result = subprocess.run(cmd, cwd=work / stage, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding="utf-8")
    print("EXIT", result.returncode, "seconds", round(time.monotonic()-start, 3),
          "children_peak_bytes", peak(), flush=True)
    if result.returncode:
        print(result.stdout, flush=True)
        raise RuntimeError("failed generator " + stage + "/" + args[0])
    for line in result.stdout.splitlines():
        if line.startswith(("PASS packed right inverse", "all 149 residuals zero", "groups 35 pairs")):
            print("DETAIL", line)


def compare(work, stage, name, expected, label):
    output = work / stage / (name + ".lean")
    reference = CLEAN / "src" / (name + ".lean")
    require(output.is_file() and not output.is_symlink(), "missing generated " + name)
    require(reference.is_file() and not reference.is_symlink(), "missing reference " + name)
    a = output.read_bytes()
    b = reference.read_bytes()
    actual = sha256(a).hexdigest()
    require(actual == expected and sha256(b).hexdigest() == expected and a == b,
            f"{name} generated={actual}, reference={sha256(b).hexdigest()}, graph={expected}")
    print(label, actual, name, flush=True)
    return len(a)


def check_chunks(work):
    """Decode the generated base-2^320 literals back into the archived signed vectors."""
    cert = json.loads((work / "W2i/Direct2i.json").read_bytes())
    text = (work / "W2iK/Chunks2iK.lean").read_text(encoding="utf-8")
    vectors = [row[-1] for group in cert["multipliers"] for row in sorted(group)] + [cert["D"]]
    chunks = re.findall(r"\bdecode (\d+) (0x[0-9a-f]+)\b", text)
    require(len(chunks) == len(vectors) == 141, "unexpected W2iK vector count")
    for row, (length, literal) in zip(vectors, chunks, strict=True):
        require(int(length) == len(row), "unexpected W2iK vector length")
        word = int(literal, 16)
        for coefficient in row:
            word, digit = divmod(word, 1 << 320)
            require(digit - (1 << 319) == coefficient, "W2iK coefficient mismatch")
        require(word == 0, "leftover high digits in W2iK")
    print("DECODE", len(vectors), "vectors", sum(map(len, vectors)), "signed coefficients")


def main():
    require(__debug__ and sys.version_info >= (3, 11), "use Python 3.11+ without -O")
    require(os.linesep == "\n", "the historical generators require POSIX LF text output")
    print("PAPER generation check", datetime.now(timezone.utc).isoformat(timespec="seconds"))
    print("Python", platform.python_version(), sys.executable, platform.system(), platform.machine())
    print("Driver", digest(Path(__file__)), "graph", digest(CLEAN / "graph.json"))
    graph = json.loads((CLEAN / "graph.json").read_text(encoding="utf-8"))
    targets = selection(graph)
    done = set()
    total = 0
    with TemporaryDirectory(prefix=".regen-", dir=HERE) as temp:
        work = Path(temp)
        copy_inputs(work, graph)
        for name, (stage, _) in targets.items():
            require(not (work / stage / (name + ".lean")).exists(), "prefilled " + name)

        def confirm(stage):
            nonlocal total
            for name, (folder, expected) in targets.items():
                if folder == stage:
                    require(name not in done, "duplicate " + name)
                    total += compare(work, stage, name, expected, "MATCH")
                    done.add(name)

        def support(stage, *names):
            for name in names:
                compare(work, stage, name, graph[name]["sha256"], "AUX")

        generate(work, "W2e", "Inverse.py")
        generate(work, "W2f", "Generate2f.py")
        confirm("W2f")
        generate(work, "W2iK", "GenInputs2iK.py", "--write")
        generate(work, "W2iK", "GenChunks2iK.py")
        check_chunks(work)
        confirm("W2iK")
        generate(work, "W2o", "Enc2o.py", "--write")
        support("W2o", "Cut2o", "Bound2o", "Plan2o")
        generate(work, "W2p", "assemble.py", "--write")
        confirm("W2p")

        # W2s reads three W1 tables. Recreate them from the smaller W0q DAG.
        generate(work, "W1u", "generate.py", "--write")
        support("W1u", "Rows0U", "Rows1U")
        generate(work, "W1v", "cells.py", "3", "--write")
        support("W1v", "Cells3V")
        generate(work, "W2s", "GenTables.py", "--write")
        confirm("W2s")
        generate(work, "W2u", "GenJet.py", "--write")
        support("W2u", "Jets2u")
        for script in ("Snaps.py", "Slice.py", "MixSnaps.py"):
            generate(work, "W2u", script, "--write")
        confirm("W2u")
        generate(work, "W2ai", "expand.py")
        confirm("W2ai")
        require(done == set(targets) and total == 44553621, "incomplete W2 generation")
    print("PASS W2", len(done), "targets", total, "bytes, 7 auxiliary checks. PAPER only.")


if __name__ == "__main__":
    main()
