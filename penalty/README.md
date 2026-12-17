# From Quasisymmetry Rigidity to a Penalty Theory for Magnetic-Axis Design

**Li Hengyu** · The University of Tokyo · [li-hengyu@g.ecc.u-tokyo.ac.jp](mailto:li-hengyu@g.ecc.u-tokyo.ac.jp)

**Submitted to arXiv** · [Both papers and AI assistance disclosure](../README.md) · [QSR on arXiv](https://arxiv.org/abs/2612.27180)

[Article with supplementary material](paper/main.pdf) · [LaTeX](paper/main.tex) · [Reproduction guide](REPRODUCE.md) · [Inputs and conventions](DATA.md) · [Run record](REPLAY.txt) · [Citation](CITATION.cff)

The Quasisymmetry Rigidity Theorem (QSR) excludes noncircular magnetic axes in a class of exactly strongly quasisymmetric equilibria. The penalty studied here is the least remaining rms variation of field strength in the toroidal Boozer angle for a given axis, allowed controls and radial observations. Its size must be derived separately from the equilibrium equations.

Consider two magnetic axes that trace the same ellipse in a poloidal projection, in opposite senses. How much toroidal variation of the magnetic field strength remains after shaping the surrounding surfaces?

In one reflection sector, the equilibrium equations select a signed combination of curvature and torsion changes. Four on-axis derivatives of the reference determine the direction in which this combination vanishes. Under the rank and regularity conditions of the paper, the minimum rms field variation in the cubic model then scales with the **cube** of the observation radius. For a fixed direction away from cancellation, it scales with the **square**. Both statements concern the first variation on an entire flux tube.

## A three-period example

The reference is a numerical 15 MA axisymmetric tokamak equilibrium with an up-down symmetric boundary. The boundary has major radius 6.2 m, horizontal minor radius 2.0 m and elongation 1.7. The magnetic axis lies at approximately 6.34 m. The [data guide](DATA.md) gives the shape, profiles, normalization and mapping to archived case names. The signed pair consists of the cosine amplitude of major radius and sine amplitude of height in geometric toroidal angle. Its Euclidean length is 10 mm. Reversing just the vertical component changes the design outcome.

| Target direction | Largest axis amplitude in the linear family | Finite calculations at 10 mm, 301 radial nodes |
|---|---:|---|
| Selected by the local rule | 10.16 mm | Core and outer rms of 0.54 and 9.38 mT |
| Vertical component reversed | 2.78 mm | Outer rms of 25.73 or 10.43 mT for two different shapes |

The linear comparison fixes the peak boundary displacement at or below 29 mm, core rms at or below 0.60 mT and outer rms at or below 9.50 mT. One set of 24 shape coefficients works at all radii and for every convex mixture of seven responses. Two translations adjust after mixing. The selected direction reaches **99.07%** of the largest amplitude over all directions in this model. At 10 mm, every angle from −37.3° to −30.7° is feasible. All angles outside (−37.5°, −30.6°) are excluded, modulo 180°. Each angle permits a new shape.

At the reflected 10 mm target, removing the core constraint leaves a minimum worst-case outer rms above 10.36 mT. Even when each response is allowed to choose its own shape, all seven separate minima exceed 10.08 mT. Section 5 explains the conditions for transferring an exclusion to a different model. The margins above the 9.50 mT limit give requirements on a uniform error estimate. They do not measure actual model errors.

The finite calculations use different limits and all retained nonaxisymmetric harmonics. At the selected axis on the 801-node grid, shaping reduces the core rms from 5.28 to 0.606 mT, a factor of **8.71**, while the maximum toroidally varying current-density rms increases by a factor of **3.89**. Both signed spectra fall outside the linear family at the applied inputs. The finite comparisons do not establish a global optimum or an exclusion for finite equilibria.

## Try the calculation

Enter `penalty/` on `main`. The two small tools require only Python 3.12 and the files here.

```sh
python3.12 -B axis_rule.py 3 2.31744 1.36096 1.150608 -0.70537468032
python3.12 -B query.py 8.187 -5.742
python3.12 -B query.py 8.187 5.742
```

The first command returns −35.04548° with the hypotheses in Sec. 2 of the paper. The other two classify the rounded axis targets as feasible and excluded for the linear family. [The guide](REPRODUCE.md) explains how to export a shape, handle an unresolved query, verify all bounds and reproduce the figures.

For the full offline check after installing the pinned packages, use

```sh
python3.12 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python -B verify.py --all
```

The verification starts from the distributed numerical inputs. It performs no equilibrium solve. The [checksums](SHA256SUMS) are local to this directory. The repository [distribution manifest](../DISTRIBUTION.sha256) covers both papers.

## Scope and citation

The [Quasisymmetry Rigidity Theorem, Theorem 1.2 (arXiv:2612.27180)](https://arxiv.org/abs/2612.27180) concerns exact strong quasisymmetry under global assumptions. The quantitative estimates here use a separate local calculation. The numerical example is retrospective. It uses no experimental measurements and makes no claim about transport, coil feasibility or stability.

Please cite the manuscript by title and author and identify the revision used. The data, scope of independent reimplementation and physical conventions are described in [DATA.md](DATA.md) and [REPRODUCE.md](REPRODUCE.md).
