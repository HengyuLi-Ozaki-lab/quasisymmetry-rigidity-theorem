# Licensing

The [Apache License, Version 2.0](LICENSE) (`Apache-2.0`) applies to the
original Lean proofs and software listed below. [NOTICE](NOTICE) gives
the project attribution.

## Files covered

- All original Lean source files (`.lean`), including generated proofs.
- All original Python and shell scripts (`.py` and `.sh`), including the
  proof generators, verification tools, paper build scripts and
  magnetic-axis design software in `penalty/`.
- The Lean build configuration in `formal/clean/` (`lakefile.toml`,
  `lake-manifest.json` and `lean-toolchain`).
- The Lean source templates
  [Jet.in](formal/generators/g2/inputs/W2u/Jet.in),
  [Header140.txt](formal/generators/g3/inputs/lean/integration/A140/Header140.txt)
  and [Header.txt](formal/generators/g3/inputs/lean/integration/W4h/Header.txt).

## Other materials

This grant excludes both manuscripts, their LaTeX sources, PDFs and
figures, as well as documentation, numerical inputs, datasets, tables,
results and verification records. Existing rights and any separately
stated terms for those materials remain unchanged. See the
[data provenance](penalty/DATA.md) and [verification provenance](docs/PROVENANCE.md).

Third-party materials and dependencies, including Lean and mathlib,
retain their own licenses.

## Citation

When using the research, please cite the relevant paper and identify
the revision used for computations. See [QSR](CITATION.cff) and
[magnetic-axis design](penalty/CITATION.cff). This citation request
adds no conditions to the Apache License.
