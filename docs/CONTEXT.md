# The conjecture and its scope

[Article, Sections 1.1–1.5](../paper/statement.tex) · [Formal statement](../formal/clean/src/QSR/Target.lean) · [Bibliographic identifiers](../records/checks/references.tsv)

## Which question does the theorem answer?

The two papers of Garren and Boozer have different roles. [Magnetic field strength of toroidal plasma equilibria](https://doi.org/10.1063/1.859915) studies restrictions on the expansion of the field strength. [Existence of quasihelically symmetric stellarators](https://doi.org/10.1063/1.859916) states a nonexistence conclusion for exact quasihelical symmetry. The broader geometric question and its relation to the metric are discussed in Sections 1 and 7 of [Burby, Kallinikos and MacKay](https://arxiv.org/abs/1912.06468). The article uses “Garren–Boozer conjecture” for that geometric question. Conjecture A is the precise version considered here.

Fix the solid torus, field and pressure. Let S be the set of global strong pairs satisfying Definition 1.1 and let K be the subset whose generators have zero strain on the closure.

| Statement | Quantifiers and role |
|---|---|
| Metric test on a generator | For a specified pair, does its generator have zero strain? Asking this for every admissible pair would require S = K. |
| Conjecture A | Whenever S has an element, K has an element. The domain, magnetic field and pressure stay fixed. |
| Geometric refinement | Each input has a circular axis. One may choose a rotation and a smooth monotone relabelling of that input's flux with nowhere zero derivative. |

The formula for the change of generator in Section 1.4 is a calculation in the article. It explains how the cross-product and one-form equations interact. It makes no assertion that the original generator has nonzero strain or that the universal version fails.

## Conditions that cannot silently be interchanged

- A single Fourier helicity in an angular chart does not by itself specify how the generator extends through the magnetic axis. For comparison, Theorem 9.14 of [Burby, Kallinikos and MacKay](https://arxiv.org/abs/1912.06468) uses density of irrational surfaces. The present theorem assumes the smooth strong pair directly.
- [Characterization of admissible quasisymmetries](https://arxiv.org/abs/2403.03352) studies what fields can admit a prescribed generator without requiring force balance. [Weakly quasisymmetric near-axis solutions to all orders](https://arxiv.org/abs/2110.13703) treats weak equations without force balance. Neither is used to pass from weak to strong symmetry in the proof.
- In [Constantin, Drivas and Ginsberg, Conjecture 1](https://arxiv.org/abs/2007.09103), Grad's conjecture concerns non-isolated equilibria with nested pressure levels. It does not assume strong quasisymmetry. The distinction matters even when the axis is circular. In [Gómez-Serrano, Liehr and Taylor](https://arxiv.org/abs/2609.24739), the magnetic field vanishes there. In [de Lacy and Sato, Theorem 1.2](https://arxiv.org/abs/2611.16688), the field does not vanish and the positive-parameter members have no nontrivial Euclidean symmetry. The absence of a global strong pair for those members is an application of the present theorem combined with that external result. It is outside the Lean dependency graph.
- [Measures of quasisymmetry for stellarators](https://arxiv.org/abs/2109.13080) compares several objectives for approximate designs. The theorem addresses exact solvability. A quantitative estimate would require an additional argument.

The three references to 2026 preprints are identified as preprints. Bibliographic checks concern identifiers and the statements used for comparison. The computational evidence for the rigidity theorem is described separately in the [verification guide](VERIFY.md).
