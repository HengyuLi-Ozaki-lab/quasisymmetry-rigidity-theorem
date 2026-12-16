# Quasisymmetry Rigidity Theorem: From strong quasisymmetry to axisymmetry in toroidal magnetohydrostatic equilibria

**Li Hengyu, The University of Tokyo**

[Manuscript (PDF)](paper/main.pdf) · [Statement](paper/statement.tex) · [Verification guide](docs/VERIFY.md) · [Paper ↔ Lean index](docs/INDEX.md) · [Proof guide](docs/PROOF.md)

Consider a smooth nonvanishing magnetic field in isotropic magnetohydrostatic equilibrium on a solid torus. Assume a strong quasisymmetry pair with a global flux function constant on the boundary, a single critical curve with definite normal Hessian, and pressure constant on flux surfaces. The critical curve is a circle. For the **same domain, field and pressure**, one can choose a rotation generator and a smooth strictly monotone relabelling of the flux with nowhere vanishing derivative. The result is existential in the generator. It gives no lower bound on approximate symmetry errors or transport.

The Quasisymmetry Rigidity Theorem (QSR) proves the equilibrium formulation of the Garren–Boozer question given in Section 1.4. Sections 1.1 and 1.5 distinguish it from the metric condition on a given generator and from Grad's conjecture. The [literature guide](docs/CONTEXT.md) identifies the scope of these comparisons.

## Where the theorem lives

- [Target.lean](formal/clean/src/QSR/Target.lean) contains the exact predicates and the closed proposition.
- [Witness197.lean](formal/clean/src/Witness197.lean) proves `QSR.Integration.conjectureA : QSR.Target.ConjectureA`.
- [Geometry.lean](formal/Geometry.lean) derives the input-dependent rotation statement. [Assembly.lean](companion/lean/Assembly.lean) exhibits the seven exclusions directly, without importing the final theorem.
- [Section 9](paper/conclusion.tex) explains how the computer-assisted argument is assembled. Some intermediate reductions in Sections 7 and 8 are inputs to the written derivations. The complete formal exclusions operate on the original hypotheses. A correspondence in the index need not identify identical intermediate statements.

## First checks

From a fresh checkout, use Python 3.12 or newer, with assertions enabled.

```sh
python3 -B scripts/integrity.py
(cd formal && python3 -B verify.py --mode reduced --out ../.runs/reduced)
sh scripts/check.sh quick
```

These commands check the distribution, source graph, arithmetic and selected eliminations. They do not run Lean. For the full build and two kernel replays, follow [Verification](docs/VERIFY.md). It specifies the pinned Lean and mathlib versions, expected outputs, environment, optional calculations and what each check establishes.

## Evidence and scope

| Material | Evidence | Boundary |
|---|---|---|
| Original theorem | **KERNEL (same machine)**. [Safe project replay](records/original/replay.txt) and [reconstruction from an empty environment](records/original/zero.txt) | Both runs were made on the originating machine. No independent rebuild on another host is claimed. |
| [Geometric consequence](records/clean-check/geometry.txt) | Lean type and axiom reports | This is a consequence for a specified input. The replay root is the existential theorem. |
| [Article](paper/main.tex) | **PAPER**. Mathematical exposition with explicit computational inputs | Requires human review, including the interpretation of the predicates. |
| [Supplement](companion) | Exact rational and integer checks and [separate Lean runs](records/companion) | These illustrate or shorten parts of the proof. They do not replace the archived dependency graph. |

The formal source snapshot is revision `ac7eed5fbdeffde09e9a2c49c6b1f482f38d2eb2`. This repository distributes a source subset of the verification archive and selected records. [Provenance](docs/PROVENANCE.md) specifies the hashes, exclusions and changes. External Lean libraries are pinned in the manifest. No compiled project objects are distributed.

## Manuscript and coefficient data

```sh
sh paper/build.sh
python3 -B scripts/arxiv.py
```

The second command creates `.runs/qsr-arxiv.tar.gz`, extracts it, tests the three standalone checks and compares a new typesetting against the paper. The archive contains the TeX sources, a generated bibliography and a small ancillary supplement. The [coefficient guide](docs/coefficients.txt) describes the seven tables used directly in the paper. The full Lean sources remain in the repository.
