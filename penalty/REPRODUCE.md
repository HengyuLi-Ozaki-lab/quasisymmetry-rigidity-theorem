# Reproducing the paper

Use a fresh copy of `penalty/`. The numerical checks were run with CPython 3.12.7, NumPy 2.4.6, SciPy 1.17.1, SymPy 1.14.0, mpmath 1.3.0 and gmpy2 2.3.2. [The README](README.md) shows installation in an isolated environment. Keep assertions enabled. All checks work offline after installing the dependencies.

## Verification

```sh
python -B verify.py
python -B verify.py --all
```

The short run checks digests, tests, the local rule, the direction-dependent minimum, recorded field spectra, the signed residual, a numerical comparison over all angles, plot data and the tube calculations. The full run adds rational verification of the response family, the endpoint calculations, the annular estimates and analytic comparisons. It ends with `PASS full reproduction`. [REPLAY.txt](REPLAY.txt) records a full run. The last digits of floating diagnostics and the time reported by the unit tests can vary.

The script checks [SHA256SUMS](SHA256SUMS) before and after verification. It checks every distributed file except the manifest itself and the run transcript. Keep new files outside this directory. Hidden directories and Python bytecode caches are ignored. The checks use the recorded equilibria, response matrices and current profiles. No equilibrium solver or formal proof compiler is required.

## From local derivatives to a candidate axis

```sh
python -B axis_rule.py 3 2.31744 1.36096 1.150608 -0.70537468032
python -B rule_proof.py
python -B direction.py
python -B local_bounds.py
```

The five arguments are the toroidal harmonic n and the four on-axis derivatives h, a, k and p₂ of Eq. (8). Use dimensionless lengths and fields as in [DATA.md](DATA.md). The first calculation gives (0.818696476, −0.574226506), an angle of −35.04548° and a quadratic prefactor of 7.40766. The four derivatives alone cannot establish the cubic rank or compute the cubic prefactor. The code rejects the three specified pressure resonances, a zero quadratic drive and a singular normalization. Near a singularity, the sensitivity to input uncertainty must be assessed separately.

[rule_proof.py](rule_proof.py) verifies the symbolic identity and compares the projected rows in all six cases modulo the quartic relation for the flux radius. It also verifies a formal example with a zero-cost vertical direction. [direction.py](direction.py) minimizes over all ten cubic field coefficients simultaneously. It reports the two principal rms values and the error along both signed directions. [local_bounds.py](local_bounds.py) encloses the leading prefactors and the direction using rational intervals. The difference between a rounded ray and the exact limiting direction matters in the limit of arbitrarily small radius.

## A signed axis query and a shape

```sh
python -B query.py 8.187 -5.742 --export ../selected-shape.json
python -B query.py 8.187 5.742
python -B query.py 4.29252 0
python -B boundary.py
```

Enter the radial cosine and vertical sine amplitudes **in mm**. These examples use rounded targets. The paper uses the [archived decimals](results/fixed7.proof.json). The query returns bounds on the smallest common factor multiplying the 29 mm, 0.60 mT and 9.50 mT limits. An upper bound at most one certifies feasibility. A lower bound greater than one excludes the target. The third example lies between the two bounds and returns `unresolved`. Near an endpoint the fast query can be inconclusive even when additional witnesses in the paper resolve the case.

The query uses the 48 directions in [compass.json](results/compass.json) and checks their index digest. Add `--verify` to recompute all 48 bounds first. The export option creates a new file only for certified feasible targets. It combines the two neighboring controls on an inner chord. Its 24 shape coefficients and seven pairs of vertex translations are rational strings in mm. The result is one feasible control. The finite equilibrium calculations used the independently optimized controls archived with the paper. For a mixture of models, mix the matrices and solve the two axis equations again as in Eq. (S3).

[boundary.py](boundary.py) checks the complete family and all refinements, including the continuous peak over both boundary angles. It verifies positivity of 28 mixed determinants and bounds the two field bands using 84 triples. For the best direction it intersects supporting half-planes. The five extra supports in [reach.json](results/reach.json) give the following outward enclosures.

| Quantity | Lower bound | Upper bound |
|---|---:|---:|
| Selected direction, mm | 10.1585636 | 10.1586970 |
| Best direction, mm | 10.2537233 | 10.2537945 |
| Selected divided by best | 0.9907126 | 0.9907325 |
| Reflected direction, mm | 2.77598688 | 2.77600297 |

The reflected result uses a separate support. [window.py](window.py) checks the 10 mm angular intervals, using four further points. These bounds apply to the given linear family with adjustable translations. For an optional fresh numerical search for global supports, run `python -B reach.py --propose ../new-reach.json` with a new path. The optimizer can give different candidates on another platform. Acceptance uses the rational verifier and needs none of the optimizer's convergence flags.

## Where each result is checked

| Paper | Primary route | Independent calculation or scope |
|---|---|---|
| Sec. 2 and S1, Fig. 1 | [Moment matrix](direction.py), [interval constants](local_bounds.py) | [Direct angular and radial least squares](direction_reference.py). [Tests](checks/test_direction.py) cover six cases, three radii, equivalent equations and rank failures. |
| Sec. 3 and S2, Fig. 2(a) | [Mixtures](envelope.py), [initial polygon](compass.py), [global length](reach.py), [reversal](reverse.py), [angles](window.py) | [Finite differences and the polar polygon](reach_reference.py) check the global comparison numerically. The tighter reflected radius and angle windows are rational checks only. |
| Sec. 4 and S3, Figs. 2(b) and 3, Table 1 | [Spline interpolation and angular weights](spectra.py), [boundary and signed support](finite.py) | [Spline continuity and angular synthesis](spectra_reference.py) and [Fourier reconstruction, all nonempty subsets of responses, and DESC synthesis](finite_reference.py). The current comparison starts from supplied aligned profiles. |
| Sec. S4 and S5 | [Mixed derivative identity](rule_proof.py), [factor and constants](endpoints.py) | [Cylindrical subspace](exact_cylinder.py) checks the rows and their dimensions. [Contour quadrature](endpoint_reference.py) independently computes endpoint constants. The general proofs remain in the paper. |
| Sec. S6 and S7 | [Inverse Gram calculation](tube.py), [illustrations](geometry_bound.py), [polynomial estimates](annulus_rates.py) | [Independent projection](tube_reference.py) compares 42 case/order pairs. [Tests](checks/test_tube.py) include smooth signals invisible on an annulus. |
| Sec. S8 and S9, Fig. S1 | [Rational kernel](analytic_price.py), [scale comparison](analytic_cover.py), [two polynomials](analytic_joint.py), [inner data](anchored.py) | [Series calculation](analytic_reference.py), [suffix sums](joint_reference.py) and [inner comparison](anchor_reference.py) |
| Sec. S9, Eq. (S19) and Table S1 | [Scale subdivisions](anchor_cover.py), [open endpoint](anchor_edge.py), [fixed budgets](ablation.py) | [147 intervals and interior trial](anchor_audit.py) and [24 prices and 147 interpolation comparisons](ablation_reference.py) |

Independent programs use common input data and conventions. Secondary programs may reuse routines from other secondary programs. The two-implementation designation applies only to the comparisons identified above. A successful cross-check of a numerical example cannot prove an asymptotic assertion. The files in [checks](checks) include checks on the printed tables, figure references and numerical rounding.

## Limits of the finite test

```sh
python -B spectra.py
python -B finite.py
python -B finite_reference.py
```

The shaped 801-node core rms is 0.606248 mT over all retained modes and 0.601422 mT with the linear model's harmonic mask. Both exceed the 0.60 mT design level. For the two actual applied boundaries the distances from the seven-response convex hull are 201.231 and 78.197 µT, respectively, for translations alone and for the shaped case. The primary test proves a separating inequality for the stored decimal coefficients. The independent route reconstructs the input and considers all 127 nonempty subsets. A prospective test needs a separate bound on the error of the signed observations and the response. Neither distance supplies such a bound for a new boundary.

## Conditional regularity calculations

In the following synthetic query, `ITER01-3` selects the archived 15 MA axisymmetric reference at toroidal harmonic n = 3. Inputs use the normalization in the [data guide](DATA.md).

```sh
python -B endpoints.py --case ITER01-3 --axis 1/1000000 0 \
  --eta 1/100000 --R 1/10 --p 6 --M 1
```

The parameter `--eta` bounds all terms in Eq. (S11). The Taylor remainder after degrees below six is bounded by `M r⁶`. The geometry budget is independent information. The 10 mm case is outside the sufficient regime of the synthetic illustration.

For the third row of Table S1, use the same upward-rounded pure interpolation threshold as for the other rows.

```sh
python -B anchored.py --file results/annulus/in06.json --ellipse 4 \
  --M 14920097141168400685435101/25000000000000000000000 \
  --chi 0 --errors 0
```

The `mT` interval multiplied by 1000 is [2.67932627323629, 2.67932627324503] µT. This calculation uses a fixed analytic budget. For the relative budget in Sec. S9 B, run

```sh
python -B budget.py --k 2 --chi 0 --inner-uT 0
python -B budget.py --k 10 --chi 0 --inner-uT 0
```

The first reports 0.637479167356002 µT and the more conservative displayed bound of 0.637 µT. The second gives zero. The [inner record](results/annulus/in06.json) uses the same seven signed coefficients at ρ = 0.06 in both comparisons. The parameter k multiplies the least norm of a nominal fit at an unknown admissible scale. A fit supplies no upper bound on the analytic norm of an actual equilibrium. The row error `--chi` uses the archived normalization. `--inner-uT` bounds angular rms at the inner observation in µT. Zero errors are conditional inputs. The signed data are retrospective.

## Figures and typesetting

```sh
python -B figure_data.py
python -m pip install -r requirements-figures.txt
python -B figures.py --out ../regenerated-figures
sh paper/build.sh
```

The first command reconstructs all eight CSV files in memory and compares their headers and entries with the [deposited data](data/figures). The optional renderer uses Matplotlib 3.11.2. Blue solid curves denote the selected axis or shaped configuration in Figs. 1 to 3. Dashes and marker shapes distinguish the alternatives in grayscale. The LaTeX build uses the four archived vector PDFs and [main.bbl](paper/main.bbl), so it works without Python. It prints the path to a clean three-pass pdfLaTeX build. The source uses the standard single-column `article` class (A4, 11 pt), Latin Modern fonts and `natbib` with `unsrtnat`. After editing citations, run pdfLaTeX, BibTeX on `main` and pdfLaTeX twice more in a working copy to regenerate the bibliography from [references.bib](paper/references.bib).
