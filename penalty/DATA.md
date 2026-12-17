# Numerical inputs and conventions

## Provenance

The **15 MA axisymmetric reference equilibrium** is a numerical tokamak test case supplied to this project. The [TASK manual, Sec. 1.2](https://bpsi.nucleng.kyoto-u.ac.jp/TASK/task-2407/task-e.pdf) identifies TASK/EQ as a two-dimensional fixed-boundary equilibrium module. The parameters here come from the supplied numerical records. No ITER discharge measurements or coil operating data enter the calculation.

The archive uses `ITER01` as an internal case label. In the Taylor data, `ITER01-3` denotes the 15 MA reference at toroidal harmonic n = 3. The suffix gives the harmonic, not a discharge number. The separate 10 MA variant has nominal central pressure 640 × (10/15)² kPa and is used only for the local comparison.

### Reference geometry and profiles

In metres the unperturbed boundary is `R = 6.2 + 2.0 cos(ϑ + 0.33 sin ϑ)` and `Z = −3.4 sin ϑ`. The label increases downward from the outboard midplane. Its horizontal minor radius is 2.0 m, the elongation is 1.7 and the geometric triangularity is sin(0.33) ≈ 0.324. The midplane midpoint at 6.2 m and the magnetic-axis radius near 6.34 m are distinct. The [M18 response](data/e4_response_n3_M18.json) gives the [normalization](data/normalization.json) used to convert between r and ρ.

The [301-node](results/blind301/rigid/input.json) and [801-node](results/blind801/rigid/input.json) VMEC++ inputs tabulate pressure in Pa (`am_aux_f`) and enclosed current in A (`ac_aux_f`) against normalized toroidal flux s = ρ² (`am_aux_s` and `ac_aux_s`). Use 0 ≤ s ≤ 1 for the physical interval. The nominal on-axis pressure is 640 kPa. The edge values are zero pressure, 15 MA and 119.51 Wb (`phiedge`). The same tables are used across shapes at each resolution. To recover the reference geometry, retain the toroidally constant terms of `rbc` and `zbs`, remove the applied mean radial correction (`final.trim_m[0]` in the associated `summary.json`), and use the VMEC angle u = −ϑ. The [manuscript tests](checks/test_paper.py) check these conventions against all seven finite inputs.

The local Taylor expansion, the numerical representations of the global background, the linear response matrices and the finite equilibrium calculations predate this analysis. They are treated as **NUMERICAL** inputs. No error bounds relating the local and global representations are available. File digests inside some records identify upstream calculations or historical analysis notes. These hashes provide no independent timestamps. The [local manifest](SHA256SUMS) covers the actual distributed inputs.

## Local rule

Use the major radius of the reference axis and its field strength as units. Let `x = R_cyl/R_ax − 1` and `z = Z/R_ax`. The pressure is `μ₀p/B_ax²`. The magnetic field in the reference is `I(W) (W_z, 1, −W_x)/(1+x)` in the cylindrical orthonormal basis. Near the axis, `W = (h x² + a z²)/2 + C x³ + D′ x z² + E x⁴ + F′ x² z² + G′ z⁴ + …`. Set `L = I′/I` and `Q = p′/I²` with primes denoting derivatives with respect to W. Subscripts 0 and 1 on L and Q give the constant and linear coefficients.

| Input | 15 MA | 10 MA | Formal rank-loss example |
|---|---:|---:|---:|
| h | 2.31744 | 1.62025238 | 2 |
| a | 1.36096 | 0.951473691 | 1 |
| C | 0.367236 | 0.257419106 | 49/9 |
| E | −3.87618 | −3.4748911 | 435/28 |
| Q₀ | −0.518292 | −0.362359891 | −101/6 |
| L₁ | 62.5043 | 67.6093681 | −306575/126 |
| Q₁ | 1.9346 | 2.77188258 | 281531/126 |

The full input rows are in [cylindrical.py](witness/cylindrical.py) and [rule_proof.py](rule_proof.py). Reflection symmetry sets the three omitted coefficients to zero. The Grad–Shafranov equation gives `k = 2D′ = h − 6C − 2Q₀` and `p₂ = a Q₀`. The direction in Sec. 2 uses only h, a, k and p₂. The cubic prefactor also depends on higher data. In the last column, k = 3. For n = 2 the vertical axis column is in the span of the hidden columns, giving zero cost through cubic order. This column is a formal local example.

The [algebraic rows](witness/algebra.json) use the positive fourth root of a/h. Each entry lists coefficients of powers 0 through 3. The [alternative records](witness/primitive.json) represent the same row constraints. The ten field columns correspond to `0, 11c, 11s, 20, 22c, 22s, 31c, 31s, 33c, 33s`, followed by two axis columns. The [graded records](data/graded.json) give 24 comparisons at six combinations of background and harmonic and four choices of degree weight. A missing radius in that file denotes weight parameter one.

## Coordinates and norms

The axis pair comprises a radial cosine and a vertical sine in the geometric toroidal angle. In the convention Re(coefficient times exp(i n φ)), their normalized amplitudes are `(d_R, −i d_Z)`. At fixed flux the field is sampled in Boozer angles, with the poloidal angle increasing clockwise from the outboard point. Positive signed m labels denote cosine–cosine products and negative labels denote sine–sine products.

| Quantity | How it is measured |
|---|---|
| Graded coefficient norm | Each Taylor degree j carries weight s^(2j) in the square, times 1/2 for m ≠ 0. Different degrees are squared separately. For the 15 MA reference at n = 3 and s = 1 its minimum singular value is 4.639070539. The unscaled two-column drive in the archived row convention has minimum singular value 4.758075268. |
| Cubic tube rms | Add all powers of the same channel, then square. Angular weights are 1/2 for m = 0 and 1/4 otherwise. The radial measure is uniform in squared radius. At R = 0.1 the smaller principal value is 0.006270486. Along the limiting direction the value is 0.006281714. Both are per unit dimensionless axis displacement. |
| Linear boundary response | The field rows are in T/m with signed m running from −8 to 8 at n = 3. The axis rows are in m/m. The common shape, translations and axes use 10 mm as the unit in the certificates. The field unit is 10 mT. |
| Finite comparison | Include all retained nonaxisymmetric toroidal harmonics. Profiles use ρ, the square root of toroidal flux divided by its edge value. Core nodes are 0.08 through 0.30 by 0.02. The outer band uses 0.30 through 0.40 by 0.02, then 0.45 through 0.95 by 0.05. Trapezoidal weights in ρ² are normalized within each band. |
| Signed continuation example | Use only the seven n = 3 channels ordered `0, +1, −1, +2, −2, +3, −3`. The analytic coordinate uses the fixed decimal `r = 0.4086168654581454 ρ`. The optional observations at 0.04 and 0.06 carry zero objective weight. |

## Files used in the design calculation

| Files | Contents |
|---|---|
| [Normalization](data/normalization.json) | The M18 reference values `R_ax` in metres, `B_ax` in tesla and `Psi` in webers. |
| [vm201](results/vm201.json), [vm401](results/vm401.json), [vm601](results/vm601.json) | Three VMEC++ linear responses. The respective applied increments are 1, 2 and 2 mm. |
| [M10](data/e4_response_n3_M10.json), [M14](data/e4_response_n3_M14.json), [M18](data/e4_response_n3_M18.json), [M22](results/jvp22.json) | Four DESC linear responses. The M22 construction uses direct differentiation. |
| [Selected target](results/fixed7.proof.json), [core-first reversal](results/flipped_all.proof.json), [outer-first reversal](results/handedness/all.json) | Applied directions, candidate controls and lower supports. The matching `.hull.json` files report checks on mixtures. |
| [Initial fan](results/compass.json) and [witnesses](results/compass) | 24 certified points and their negatives, used in Fig. 2 and the fast query. [The initial comparison](results/handedness.json) contains coarser bounds for the reversed ray and global length. |
| [Global length](results/reach.json), [reflected ray](results/reverse_radius.json), [10 mm range](results/window.json) | Additional candidates for three separate refinements, all rechecked from the original responses. |
| [301](results/blind301), [801](results/blind801), [reversed core](results/core301), [reversed outer](results/shell301) | VMEC++ fixed-boundary inputs, half-grid spectra, axis records and diagnostics. `rigid` uses translations only. `shaped` uses the indicated design. Historical `passed` flags refer to the original calculation's own tests. For example, a reversed run may pass a test of a predicted overrun while violating the 10 mT cap. |
| [Current-limited shape](results/check801), [small-amplitude case](results/small801) | The alternative shape uses the same 801-node translation reference. The smaller case supplies auxiliary continuation data. |
| [Adjusted DESC](results/feedback14) and [unadjusted transfer](results/transfer14) | Signed mode arrays and recorded calibration tests. Direct transfer misses the target. |
| [Analytic examples](results/annulus) | Signed observations, enclosures, polynomials and subdivisions. `P` denotes the shaped 801-node case, `AU` the current-constrained trial and `small_x10` a rescaling of the small case. |
| [Plot data](data/figures) | CSV files with units in the headers. [figure_data.py](figure_data.py) reconstructs all columns. |

The control labels are triples `(component, m, j)`. Use cos(mϑ) for m ≥ 0, sin(|m|ϑ) otherwise. Multiply by cos(3φ) for j = 1 or sin(3φ) for j = −1. The poloidal boundary label ϑ increases downward. The two m = 0 coefficients are the radial and vertical translations. The peak measures motion of registered boundary points, including tangential motion.

## Finite field and current records

The original calculations used [VMEC++ 0.9.4](https://pypi.org/project/vmecpp/0.9.4/) and [booz_xform 0.1.0](https://pypi.org/project/booz-xform/0.1.0/). In each `field.npz`, `s` is half-grid flux, `xm` and `xn` are mode numbers and `b` gives cosine amplitudes in tesla. In cos(mu − Nv) take u = −α and v = ζ. For each positive m add the −3 and +3 coefficients for the cosine channel and subtract the +3 coefficient from the −3 coefficient for the sine channel. The unpaired m = 0 mode uses N = 3. The signed spectrum test fixes all applied n = 3 coefficients, including translations. It does not allow a new axis adjustment.

The current profile starts from `aligned.profile_Am2` and `aligned.s` in each `resonance.json`. These records follow geometric poloidal alignment and removal of the toroidal mean. The 801-node grid used 384 poloidal and 48 toroidal positions. The programs recover maxima on stored layers between ρ = 0.30 and 0.95. No current density is reconstructed from raw equilibrium output.

The [DESC 0.17.4](https://pypi.org/project/desc-opt/0.17.4/) spectra use the real product basis. `B` and `mn` have truncation (24, 6). `Bh` and `mnh` use (32, 8). Both comparisons remove every harmonic with zero toroidal index.

## Evidence

**PAPER** covers the stated mathematical arguments and their assumptions. **NUMERICAL** identifies the supplied inputs and computed equilibria. **REPRODUCED** applies only to calculations checked with two implementations that share data and conventions but no computational code between the two routes. These checks were run on the same machine. See the [reproduction guide](REPRODUCE.md) for their scope. Exact rational and interval tests apply to the archived decimals. They supply no discrepancy bound for a different equilibrium.

**KERNEL (same machine)** is a designation of the companion formal rigidity project. No result in this directory carries that designation.
