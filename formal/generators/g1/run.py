"""A197 W1 source regeneration. Usage from this directory: python -B run.py."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
CLEAN = HERE.parents[1] / "clean"
THRESHOLD = 262144
CELLS = [f"Cells{i}V" for i in range(69)]
INPUTS = {
    "experiments/review13/lean_review/fused.json",
    "lean/integration/A55/Calculate55.py",
    "lean/integration/W0q/DataW0q.json",
    "lean/integration/W1t/encode.py",
    "lean/integration/W1t/smoke.py",
    "lean/integration/W1u/generate.py",
    "lean/integration/W1v/cells.py",
    "lean/integration/W1w/join.py",
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def targets():
    raw = (CLEAN / "graph.json").read_bytes()
    graph = json.loads(raw)
    print("GRAPH", digest(raw), "clean/graph.json", "modules", len(graph))
    selected = {}
    for name, item in graph.items():
        source = Path(item["source"])
        if not source.parent.name.startswith("W1"):
            continue
        require(source.name == name + ".lean", "unexpected module path " + str(source))
        size = (CLEAN / "src" / source.name).stat().st_size
        if size >= THRESHOLD:
            selected[name] = item
            print("TARGET", item["sha256"], item["source"], size)
    # Do not silently omit inputs if the manifest or the size filter drifts.
    require(set(selected) == {"Rows1U", "ValuesW", *CELLS}, "A197 W1 selection changed")
    return selected


def copy_inputs(work):
    manifest = (HERE / "inputs.sha256").read_text(encoding="utf-8").splitlines()
    seen = set()
    for line in manifest:
        expected, name = line.split("  ", 1)
        require(name in INPUTS and name not in seen, "unexpected input " + name)
        src = HERE / "inputs" / name
        data = src.read_bytes()
        require(digest(data) == expected, "input digest mismatch for " + name)
        dest = work / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
        require(dest.read_bytes() == data, "bad copy " + name)
        print("INPUT", expected, name, len(data))
        seen.add(name)
    require(seen == INPUTS, "missing A197 W1 inputs")


def report_rss():
    try:
        import resource
    except ImportError:
        return
    if sys.platform.startswith("linux") or sys.platform == "darwin":
        rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        print("CHILD_MAXRSS_BYTES_SO_FAR", rss if sys.platform == "darwin" else rss * 1024)


def replay_cells():
    """Use the original evaluator and emitter with last-use eviction in the second pass."""
    cwd = Path.cwd()
    require(cwd.is_relative_to(HERE) and len(cwd.relative_to(HERE).parts) == 4
            and cwd.parents[2].name.startswith("work-")
            and cwd == cwd.parents[2]/"lean/integration/W1v", "isolated worker required")
    require(__debug__, "generator assertions must be active")
    sys.argv = ["cells.py", "--write"]  # prepare the original schedule, emit nothing yet
    v = runpy.run_path("cells.py", run_name="__main__")
    cache = v["g"]
    cache[:] = [None] * len(cache)
    counts = v["calls"]
    expected = counts.copy()
    counts.clear()
    require(len(v["batches"]) == len(CELLS), "wrong block count")
    visited = 0
    for b, (nodes, exported, _, _) in enumerate(v["batches"]):
        for i in nodes:
            deps = v["deps"](i)
            require(i == v["K"][visited] and cache[i] is None, "bad node order")
            require(all(cache[j] is not None for j in deps), "dependency evicted early")
            result = v["evaluateU"](i)
            require(len(result[3]) == v["shape"][i], "node support changed")
            for j in deps:
                if v["last"][j] == v["order"][i]:
                    cache[j] = None
            visited += 1
        require(all(cache[i] is not None for i in exported), "lost boundary value")
        v["emit"](b)
    require(visited == len(v["K"]) and counts == expected, "unexpected arithmetic count")
    print("STREAM", "blocks", len(CELLS), "nodes", visited, "operations", sum(counts.values()))


def run_generator(work, folder, *args):
    cwd = work / "lean/integration" / folder
    flags = ["-B", "-I", "-S", "-X", "utf8"]
    print("CWD", cwd.relative_to(work))
    print("COMMAND", "python", *flags, *args, flush=True)
    # Every child has a fresh working tree. No Lean command or external project import.
    start = time.monotonic()
    result = subprocess.run([sys.executable, *flags, *args], cwd=cwd, check=False)
    print("EXIT", result.returncode, "seconds", round(time.monotonic() - start, 3))
    report_rss()
    result.check_returncode()
    return cwd


def compare(name, item, output):
    candidate = (output / (name + ".lean")).read_bytes()
    archived = (CLEAN / "src" / (name + ".lean")).read_bytes()
    got = digest(candidate)
    require(digest(archived) == item["sha256"], "archived SHA-256 mismatch " + name)
    require(candidate == archived, f"regenerated bytes differ {name} SHA-256 {got}")
    require(got == item["sha256"], "regenerated SHA-256 mismatch " + name)
    print("MATCH", got, name, flush=True)
    return len(candidate)


def main():
    print("COMMAND python -B run.py")
    print("PYTHON", sys.version.replace("\n", " "), sys.platform)
    print("DEPENDENCIES Python standard library only")
    print("DRIVER", digest(Path(__file__).read_bytes()), "run.py")
    selected = targets()
    done = {}
    with tempfile.TemporaryDirectory(prefix="work-", dir=HERE) as temp:
        work = Path(temp)
        copy_inputs(work)
        (work / "lean/integration/W1u/pending").mkdir()
        out = run_generator(work, "W1u", "generate.py", "--write")
        done["Rows1U"] = compare("Rows1U", selected["Rows1U"], out)
        out = run_generator(work, "W1v", "../../../../run.py", "--stream")
        for name in CELLS:
            done[name] = compare(name, selected[name], out)
        out = run_generator(work, "W1w", "join.py", "--write")
        done["ValuesW"] = compare("ValuesW", selected["ValuesW"], out)
    require(set(done) == set(selected), "incomplete W1 regeneration")
    print("PASS", len(done), "modules", sum(done.values()), "bytes")


if __name__ == "__main__":
    if sys.argv[1:] == ["--stream"]:
        replay_cells()
    elif len(sys.argv) == 1:
        main()
    else:
        raise SystemExit("usage: python -B run.py")
