# Reproduction guide

All commands run inside `penalty/`. The tested environment uses CPython 3.12.2, NumPy 2.4.6, SciPy 1.17.1, SymPy 1.14.0, mpmath 1.3.0 and gmpy2 2.3.2. Install [the pinned dependencies](requirements.txt) in an isolated environment as shown in the [README](README.md). Keep Python assertions enabled. The verification command checks the manifest before and after running and restricts the numerical library thread counts. It does not update any numerical record.

## Entry points

| Command | Expected result |
|---|---|
| `python -B verify.py` | Digests, 25 unit tests, isolated singular radii, 24 graded metrics, stored spectra and full-tube calculations |
| `python -B verify.py --all` | All of the above plus the endpoint algebra, annular comparisons, polynomial witnesses, one-point test, ablations and secondary calculations |
| `python -B spectra.py` | Core and outer RMS values, current diagnostics and a signed radial table in physical units |
| `python -B graded.py` | Weighted minima for six backgrounds and four degree weights per case |
| `sh paper/build.sh` | A three-pass pdfLaTeX build in a new temporary directory. The printed path contains the regenerated PDF. |

The complete Python run ends with `PASS full reproduction`. [REPLAY.txt](REPLAY.txt) records one such run. Floating diagnostics can vary in their last digits. A printed historical failure of a proposed inequality is an expected negative result if the corresponding verification passes. Use the exit status to judge success. The verification does not require a compiler for Lean, a GPU, a live service, or solver installations.

## How to check a claim

| Paper | Calculation | Second calculation or cross-check |
|---|---|---|
| Section 2, Table 1 | [Algebraic rows](witness/algebra.json), [isolation of exceptional radii](witness/poles.py), [graded coefficients](graded.py) | [Cylindrical construction](exact_cylinder.py) tests the projected subspace by annihilation and dimension |
| Theorem 1 and Appendix A | [Endpoint factor and constants](endpoints.py), [saved factors](results/endpoints.json) | [Contour quadrature](endpoint_reference.py) computes the factors separately |
| Theorem 2 and Table 2 | [Inverse Gram calculation](tube.py) and [conditional examples](geometry_bound.py) | [Quadrature and projection](tube_reference.py) compares 42 case/order pairs |
| Theorem 3 | [Polynomial normalizations](annulus_rates.py) | [Tube tests](checks/test_tube.py) include smooth cutoffs invisible on an annulus. The asymptotic proof is in the paper. |
| Proposition 4 | [Rational kernel](analytic_price.py) and [inner constraints](anchored.py) | [Coefficient expansion](analytic_reference.py) and [anchored comparison](anchor_reference.py) |
| Table 3, Figure 2 | [Spline and Parseval reconstruction](spectra.py) | [Independent spline and angular synthesis](spectra_reference.py) for the VMEC++ strength spectra |
| Section 7.2 and Proposition 5 | [194 pieces](analytic_cover.py) and [two polynomials](analytic_joint.py) | [Series comparison](analytic_reference.py) and [suffix tests](joint_reference.py) |
| Table 4 and equation (7.1) | [Cover](anchor_cover.py), [endpoint refinement](anchor_edge.py) and [joint errors](budget.py) | [Independent calculation](anchor_audit.py) of all 147 pieces and the interior trial |
| Table 5 | [Removal of constraints and fixed budgets](ablation.py) | [24 numerical prices and 147 interpolation comparisons](ablation_reference.py) |

The five tables are also compared directly with the records by [test_paper.py](checks/test_paper.py). Integer, rational and interval decisions are distinguished from floating comparisons in the source. The secondary programs share inputs and conventions with the primary programs. Secondary programs can share routines with one another. A comparison with a secondary implementation is evidence for that calculation only.

## Fixed absolute budget

To reproduce the third row of Table 5, run

```sh
python -B anchored.py --file results/annulus/in06.json --ellipse 4 \
  --M 14920097141168400685435101/25000000000000000000000 \
  --chi 0 --errors 0
```

The `mT` field is an interval in millitesla. Multiplication by 1000 gives [2.67932627323629, 2.67932627324503] µT. The `RMS` field is dimensionless. Here `M` is the upward-rounded minimum norm for pure interpolation with zero core, at a fixed ellipse scale. A trial multiplier proposed by the search is checked against both primal and dual inequalities. The printed enclosure is for the specified input and finite-dimensional calculation of the infinite-series problem. It does not bound the error of equilibrium reconstruction.

## Relative budget and a test of the hypothesis

The file [in06.json](results/annulus/in06.json) contains twelve core observations and one inner observation. For a scale λ greater than 19/11, let F be the least analytic norm needed to fit all of them with the prescribed drive. Let Z be the corresponding norm with the twelve targets replaced by zero. The extra value is fixed in both. The relative hypothesis is an **upper** bound of k times the nominal F at an unknown admissible scale. The lower bound F supplied by a fit cannot justify this upper hypothesis.

```sh
python -B budget.py --k 2 --chi 0 --inner-uT 0
python -B budget.py --k 10 --chi 0 --inner-uT 0
```

The first command reports a positive bound. The second returns zero, as required by the failure of a uniform tenfold separation. `--chi` bounds the Euclidean norm of the three row errors in the archived normalization. `--inner-uT` bounds the angular RMS error of the seven coefficients at the additional radius in microtesla. Both are nonnegative. The program combines [the main interval partition](results/annulus/anchor_cover.json) with [the refined left endpoint](results/annulus/edge.json) and evaluates the support inequality on each piece. Its rounded formula is the simpler conservative bound from Section 7.4.

A prospective test would determine the operating conditions, the background, a defensible absolute budget or a separately calibrated reference, the angle convention, the input axis and the uncertainty set before using any held-out core samples. If the observed core RMS plus its error upper bound falls below the conditional lower bound, the joint assumptions are contradicted. Agreement cannot establish the existence or regularity of an equilibrium.

## Finite endpoints

The following is a synthetic input example in normalized units.

```sh
python -B endpoints.py --case ITER01-3 --axis 1/1000000 0 \
  --eta 1/100000 --R 1/10 --p 6 --M 1
```

Here `--eta` bounds all terms in (3.1), `--R` is a dimensionless flux radius, and `--M` controls the remainder after the polynomial of degree less than six. The matrix is fixed by the case label. The direction alone cannot determine the geometry bound. The records in [geometry_bound.json](results/geometry_bound.json) are explicitly synthetic. The 10 mm numerical design lies outside the range of that illustration.
