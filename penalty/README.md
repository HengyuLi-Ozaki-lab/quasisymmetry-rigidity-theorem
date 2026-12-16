# Magnetic-axis displacement and lower bounds on quasi-axisymmetry breaking

**Li Hengyu** · The University of Tokyo · [li-hengyu@g.ecc.u-tokyo.ac.jp](mailto:li-hengyu@g.ecc.u-tokyo.ac.jp)

[Paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Reproduction guide](REPRODUCE.md) · [Inputs and conventions](DATA.md) · [Run record](REPLAY.txt) · [Citation](CITATION.cff)

How small can a prescribed harmonic of the Boozer field strength be when the magnetic axis is displaced and the surrounding surfaces can be shaped? The answer depends on which radii are observed and how the admissible variation between those radii is bounded.

The [companion rigidity manuscript](https://github.com/HengyuLi-Ozaki-lab/quasisymmetry-rigidity-theorem/blob/9a87fe53dd85a821b679eca7b121d002e706ef03/paper/main.pdf) concerns **exact strong quasisymmetry**. Its Theorem 1.2 implies a circular axis under the stated global hypotheses. The present calculation uses a separate local argument. It gives conditional bounds on one reflection sector. It neither assumes a numerical stability modulus for the rigidity theorem nor inherits its proof status.

## Main results

- **Two equilibria.** Three compatibility conditions at cubic order have a residual bounded quadratically in specified changes of geometry and profiles. Comparing the two endpoints requires a common smooth flux chart.
- **Full tube and annulus.** The direction of the displacement controls two rates on a full tube. Removing an inner interval changes the inference. A finite derivative budget can allow zero signal on the annulus. An analytic budget leads to a continuation bound and a transition in the number of Gauss nodes.
- **Signed samples.** For one retrospective numerical design, twelve core radii admit a common vanishing alternative under any set of scale budgets admitting a common fit. Requiring one additional signed observation at normalized radius 0.06 raises the minimum norm for vanishing to at least 9.17 times the minimum for fitting. The same enclosure for the worst ratio survives removal of the three compatibility rows. The fixed-budget comparison in Table 5 separates these effects.

The matching upper constructions are functions in a relaxed class. Their realizability as smooth equilibria is open. There are no device measurements, fitted measurement uncertainties, transport predictions or operational recommendations here.

## Reproduce

Use a clean checkout of the `penalty-paper` branch and enter its `penalty` directory. With Python 3.12 and a POSIX shell, run

```sh
python3.12 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python -B verify.py
python -B verify.py --all
```

After dependency installation the checks work offline. Compilation of the paper is optional and independent of Python.

```sh
sh paper/build.sh
```

For the 147-piece calculation at a relative budget of two, run

```sh
python -B budget.py --k 2 --chi 0 --inner-uT 0
```

The printed conditional lower bound is **0.637479167356002 µT**. This example sets the row discrepancy and inner observation error to zero as mathematical inputs. Neither value has been established for a device. See [the guide](REPRODUCE.md) for the meaning of the relative budget and the independent fixed-budget test.

## Scope of the numerical comparison

| Computation | Translation reference, mT | Design P, mT | Core reduction factor |
|---|---:|---:|---:|
| VMEC++ 301 | 4.711215 | 0.539024 | 8.7403 |
| VMEC++ 801 | 5.280663 | 0.606248 | 8.7104 |
| DESC after translation adjustment | 4.387674 | 0.543261 | 8.0766 |

These are flux-weighted RMS values over **all retained non-axisymmetric modes**. The seven-channel functional in the analytic example is a different quantity. The maximum outer-layer current diagnostic on the 801 grid rises from 9.981 to 38.805 kA/m². A current-limited alternative misses both its 1.30 mT and fourfold targets. Direct transfer to DESC misses the axis target. The numerical spectrum alone cannot establish the regularity assumptions of the theorems.

## Repository boundary and citation

The subdirectory is self-contained. Its [checksums](SHA256SUMS) cover the local analysis code, numerical inputs and records, build script, dependency pins and article source. The root distribution manifest belongs to the separate QSR snapshot at revision `9a87fe5`. Neither the QSR formal build nor an equilibrium solver is part of this reproduction.

Please cite the manuscript by title and author and identify the revision of this directory used in a computation. The [citation file](CITATION.cff) records the author and manuscript metadata. The software versions and provenance of the numerical inputs are listed in [DATA.md](DATA.md).
