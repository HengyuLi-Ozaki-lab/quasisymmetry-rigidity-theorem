# How to verify the theorem

Run commands from the repository root in a writable checkout. Use an unoptimized Python 3.12 or later and a POSIX shell. The main proof check uses only the standard Python library and the pinned Lean environment. Avoid Python `-O`, which disables assertions. Each call to `verify.py` needs a **new** output directory. The commands below use distinct names.

## 1. Inventory and arithmetic

```sh
unset PYTHONOPTIMIZE
python3 -B scripts/integrity.py
(cd formal && python3 -B -u verify.py --mode reduced --out ../.runs/preflight)
(cd formal && python3 -B large_sources.py --check)
sh scripts/check.sh quick
```

The inventory compares distributed files to the two manifests, checks the original source paths and digests, and reads the recorded verification conclusions. The reduced check independently reads the source graph and the two integer combinations. Expect `PASS source hashes and DAG 5084 modules` and `REDUCED PASS`. The large-source check compares 117 files of at least 256 KiB with logged generator results. It does not rerun those generators.

The quick supplement recovers the two uncompressed systems and multipliers from the Lean sources, checks the integer combinations, verifies the radial determinant and the modular eliminations, and generates the two compact Lean certificates in `companion/tmp/slow-lean/`. The final two determinant residues for the 23-dimensional systems are 2 and 12 modulo 43. No result of Step 1 checks the physical premises with Lean.

## 2. Install upstream dependencies

Use [Lean 4.19.0](../formal/clean/lean-toolchain) and the exact commits in [lake-manifest.json](../formal/clean/lake-manifest.json), including mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. With Elan and network access, the intended bootstrap is

```sh
export ELAN_TOOLCHAIN=leanprover/lean4:v4.19.0
elan toolchain install "$ELAN_TOOLCHAIN"
lean --version
(cd formal/clean && lake exe cache get)
```

This bootstrap is provided for a fresh host. The originating machine used an existing installation and prebuilt dependencies. Keep the manifest unchanged. For existing packages append `--packages "/absolute/path/to/.lake/packages"` to each subsequent verifier command. The directory must contain one subdirectory per pinned package with its built library under `.lake/build/lib/lean`. Where upstream Git metadata is unavailable, verify revisions independently. The verifier checks each available Git revision. A standalone `lake build` uses the older library target and will not build the theorem.

## 3. Build and replay

```sh
(cd formal && python3 -B -u verify.py --mode full --jobs 2 --out ../.runs/full)
```

Use an initially empty project build. The supervisor invokes Lean on each module in import order using [graph.json](../formal/clean/graph.json), checks the resulting objects, and recompiles the root. It checks the printed types, axiom sets, geometric corollary, import inventory and graph. It then runs the two replays and checks that object hashes stayed fixed. The expected final line ends with `PASS full 5084 project modules.` Inspect the exit status and keep the log directory. A successful source scan alone cannot certify a proof.

The original [project replay](../records/original/replay.txt) took about 10 hours. The [empty-environment reconstruction](../records/original/zero.txt) took about 12 hours. These are recorded timings for the two replay passes alone. Compilation and the other audits take additional time. For limited memory use `--jobs 1`. On interruption inspect the last compile log, retain the build and stamps, then resume with a new output directory.

```sh
(cd formal && python3 -B -u verify.py --mode resume --jobs 1 --out ../.runs/resumed)
```

With a completed, validated build, `--mode postbuild` omits both replays. The `replay` and `zero` modes run the corresponding single pass. None of these modes alone has the scope of a fresh full run. See [the driver](../formal/verify.py) for the exact checks. Only `propext`, `Classical.choice` and `Quot.sound` are admitted in the theorem's dependency closure. The recorded closure contains 158,257 declarations, including 94,441 project declarations in 4,879 project modules. The empty kernel reconstructs 159,480 declarations because other declarations are created alongside those needed. Its initial environment has zero imports and zero declarations.

## 4. Optional computations and companion proofs

The following steps are independent of the main build except that the companion Lean checks require the compiled project and dependencies.

```sh
python3 -m venv .runs/env
. .runs/env/bin/activate
python3 -m pip install 'sympy==1.14.0'
sh scripts/check.sh algebra
(cd formal && python3 -B large_sources.py --run)
```

The symbolic checks were exercised with Python 3.12 and SymPy 1.14.0. They recompute selected position equations, leading balances, eliminations and table comparisons. The last command regenerates the large Lean files in temporary directories and compares bytes. It includes the terminal nine-file reconstruction. For that reconstruction alone use `(cd formal/terminal/W0Ua && python3 -B regenerate.py)`. All polynomial identities used by the formal theorem are already supplied as Lean sources. No symbolic package is invoked by the main build.

```sh
sh companion/lean/local.sh
```

The companion driver uses `lean` on PATH by default. It reads `formal/clean/build` and the conventional package locations. For another compiled tree export `QSR_CLEAN_ROOT` pointing at its clean directory. For external packages set `QSR_LEAN_PATH` to the colon-separated project build directory and upstream library directories. `LEAN` may be set to the absolute path of the pinned executable. Outputs go to `companion/logs/` and `companion/tmp/`. The [bridge check](../companion/lean/bridge.py) type-checks replacements at the original interface using Lean input in memory. It leaves the archived source unchanged.

## 5. Typesetting and statement index

Use a TeX Live distribution with pdfLaTeX, BibTeX, the AMS article class and amsplain style, newtx, TikZ, microtype and the standard packages in [main.tex](../paper/main.tex), plus Poppler's pdfinfo and pdftotext. The recorded builds used TeX Live 2026 with shell escape disabled. All figures are drawn by TeX. A warning from epstopdf about disabled shell escape is harmless here.

```sh
sh paper/build.sh
python3 -B scripts/arxiv.py
sh scripts/check.sh quick
python3 -B scripts/index.py
```

The paper build writes the PDF and auxiliary data. The archive script uses the generated `main.bbl` and omits the PDF, logs and unused files. It tests a clean extraction, including the ancillary scripts. The index reads the typeset labels, archived dependency trace and recorded companion logs. It validates source hashes and uses breadth-first search to reconstruct shortest paths to the original declarations. To bind it to new local logs after completing both companion runs, use `python3 -B scripts/index.py --local`. Page numbers may change with TeX versions. The integrity check is intended for an unmodified checkout before rebuilding the PDF or index.
