# Inputs, conventions and scope

## Provenance

The background inputs were supplied as numerical data for this research project. ITER01 denotes an axisymmetric test configuration with nominal plasma current 15 MA and central pressure 640 kPa. Its 10 MA variant scales the central pressure by (10/15)². The reference parameters are associated with the TASK/EQ ITER01 specification and its numerical representations. The case label does not identify a measurement on ITER. There are no experimental traces or coil operating data in this package.

The local Taylor inputs are the finite decimals in Section 3.1 and [witness/cylindrical.py](witness/cylindrical.py). Algebraic checks take those decimals exactly. The available data do not bound the difference between these local inputs and the global reference used for the numerical design. The original local extraction, the numerical equilibrium solves and the selection of the boundary coefficients precede this package.

## Files and units

| Files | Contents |
|---|---|
| [witness/algebra.json](witness/algebra.json) | A 3 by 12 array per case over the quartic extension in the paper. Each entry lists four rational coefficients in ascending powers of the positive fourth root. |
| [witness/primitive.json](witness/primitive.json) | Independent numerical representation of the same projected rows for comparison. The two files encode the same physical convention. |
| [data/graded.json](data/graded.json) | The 24 numerical records from the two earlier projected-coefficient calculations, with case labels added and timing fields omitted. A missing radius means weight parameter one. |
| [data/normalization.json](data/normalization.json) | The three scalars needed from the M18 numerical reference. `R_ax` is in metres, `B_ax` in tesla, and `Psi` in webers. The digest identifies the original larger response record. |
| [results/blind301](results/blind301) and [results/blind801](results/blind801) | Final fixed-boundary input files, archived half-grid field spectra, axis and strength summaries, and current profiles. `rigid` means cross-section translations only. `shaped` denotes design P. |
| [results/check801](results/check801) | Current-limited alternative. Its reference arm is the translation calculation from the 801 grid. |
| [results/feedback14](results/feedback14) and [transfer14](results/transfer14) | DESC comparison with translations adjusted, plus the recorded outcome for direct transfer. |
| [results/small801](results/small801) and [fixed7.proof.json](results/fixed7.proof.json) | Auxiliary small-amplitude summary and original direction/control record. The analytic checks use the latter for its direction vector. |
| [results/annulus](results/annulus) | Signed samples, rational and interval certificates, finite witnesses, and numerical diagnostic records. `P` uses the shaped 801 case, `AU` the current-limited alternative, and `small_x10` a rescaling of the small case. |

The fields `registration`, `record`, `BH` and `BI` in derived files can contain hashes of dated research notes. The corresponding constants in the scripts preserve historical metadata. These notes are not required for the mathematics and are not distributed. Likewise, a source digest can identify a prior solver output or an upstream file that is not shipped. No external timestamp, signed provenance or verification of withheld inputs is claimed. [SHA256SUMS](SHA256SUMS) covers the actual local inputs to the checks.

## Which norm is being tested?

The axis data are the cosine amplitude of cylindrical radius and sine amplitude of height at geometric toroidal harmonic n. The normalized complex pair is (d_R, −i d_Z). Field strength is divided by the reference axial strength. The real channel order is 0, +1, −1, +2, −2, +3, −3 in the analytic records. The positive labels denote cosine–cosine products and the negative labels denote sine–sine products. The poloidal angle increases clockwise from the outboard point. The toroidal angle is the Boozer angle for field observations, and the geometric angle for the physical axis.

- **Graded coefficient norm.** Each Taylor coefficient of degree j is weighted by s^(2j) in the squared norm, with an additional factor 1/2 for nonzero poloidal modes. No cross terms between orders are used. At ITER01, n = 3, s = 1, its least singular value is 4.639070539. The least singular value of the unscaled drive matrix D in the archived rows is 4.758075268.
- **Surface and tube norms.** The surface norm combines equal angular harmonics across degrees before squaring. Its squared weights are 1/2 for channel 0 and 1/4 otherwise. The tube uses a uniform measure in squared normalized flux radius. The least cubic tube RMS per unit displacement at R = 0.1 in the same case is 0.006270486. The single-surface minimum can be zero.
- **Finite numerical design.** The radial coordinate is ρ, the square root of enclosed toroidal flux divided by edge flux. The analytic example uses r = 0.4086168654581454 ρ. The exact decimal scale is fixed independently of numerical rounding in a new evaluation of the square root. The core has twelve radii with trapezoidal weights in ρ². The inner constraints at 0.04 and 0.06 have zero objective weight. The reported full numerical RMS includes every retained non-axisymmetric toroidal harmonic.

## Recovery from numerical archives

The original fixed-boundary computations used [VMEC++ 0.9.4](https://pypi.org/project/vmecpp/0.9.4/) and [booz_xform 0.1.0](https://pypi.org/project/booz-xform/0.1.0/). Each `field.npz` contains the half-grid flux coordinate `s`, mode indices `xm` and `xn`, and cosine amplitudes `b` in tesla. The other arrays record geometric coefficients and transform data. In the convention cos(mu − Nv), set u = −α and v = ζ. At fixed positive m, use the sum of the −3 and +3 coefficients for the cosine channel, and the −3 coefficient minus the +3 coefficient for the sine channel. [spectra.py](spectra.py) verifies these signs directly against the stored analytic observations. [spectra_reference.py](spectra_reference.py) synthesizes the angles and projects back onto the real basis.

The current comparison starts with `aligned.profile_Am2` and `aligned.s` in each `resonance.json`. These arrays were computed from toroidal current density after alignment at geometric poloidal angle and removal of the toroidal mean, using a 384 by 48 angular grid for the 801 case. The script recomputes the maximum on the stored layers from ρ = 0.30 to 0.95. It does not recompute current density from raw equilibrium output.

The [DESC 0.17.4](https://pypi.org/project/desc-opt/0.17.4/) product-basis spectra are `B` with indices `mn` and comparison arrays `Bh` with indices `mnh`. Only nonzero toroidal modes enter the RMS. The main result uses (24, 6) and the higher truncation uses (32, 8). Both are checked. The adjustment is conditional on the target axis. A direct-transfer failure remains in [the transfer record](results/transfer14/transfer.json).

## Evidence levels

**PAPER** denotes the arguments in the manuscript, including conditional rates and their scope. **NUMERICAL** denotes supplied background decimals, computed equilibria, derived spectra and current profiles. **REPRODUCED** applies narrowly to comparisons where the primary and secondary calculations use separate implementations, as detailed in the guide. Their data and conventions are shared, and both were run on the same host. The exact polynomial and interval calculations establish results for their stated inputs. A second numerical calculation is a consistency check on those results.

**KERNEL (same machine)** is a designation used in the companion project for the formal rigidity theorem. It does not apply to any result in this directory. No external replication or continuous-equilibrium existence theorem for the numerical designs is asserted.
