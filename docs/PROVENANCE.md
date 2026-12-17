# Provenance and verification scope

## Papers and AI assistance

The [QSR preprint](https://arxiv.org/abs/2612.27180) and its formal verification materials are accompanied by a [second manuscript on magnetic-axis design](../penalty/README.md). The archived manuscripts and their sources are preserved from [the QSR revision](https://github.com/HengyuLi-Ozaki-lab/quasisymmetry-rigidity-theorem/tree/9b2ac23e9359471b53696f43d440c3665620d3bd/paper) and [the penalty revision](https://github.com/HengyuLi-Ozaki-lab/quasisymmetry-rigidity-theorem/tree/daa6ef50ebad419a3381e72c795e43ffc0ebb49f/penalty/paper).

The author used OpenAI GPT-6.3 Astra through Codex to assist with mathematical derivations, computational checks and manuscript preparation. For QSR, this included developing Lean 4 proofs, diagnosing proof failures and running the verification procedures. The evidence for the formal result comes from the Lean kernel checks recorded below. Independent reproduction on a different machine remains open.

The [penalty computations](../penalty/REPRODUCE.md) have their own [checksums](../penalty/SHA256SUMS) and [run record](../penalty/REPLAY.txt). The QSR kernel checks cover the formal rigidity theorem. The quantitative estimates and numerical design results in the second paper have a separate scope of verification.

## Source identity

The source archive used to prepare the formal distribution was `qsr-a197-verification-1.tar.gz`. The archive itself is not required to rebuild the theorem from this checkout.

| Object | SHA-256 |
|---|---|
| Original archive | `86b2daa56a8276478a06aab8d173033f0667f0dcc7629cb935f2029c0b3407d7` |
| Original manifest | `e34ebf3109f15e3de8d639daf05900080cfdccc1bd1d45d096d46acf07078445` |
| [Formal input manifest](../formal/MANIFEST.sha256) | `0afeaccd3fd10d0cda05c7d9c284c490d0bd49d43b7cd3657f3de5d08ab0daea` |
| [Target](../formal/clean/src/QSR/Target.lean) | `3bc8a008569a2ddd7305d46a966662ddc9dc96b7781bad41e581ea68ed238241` |
| [Root](../formal/clean/src/Witness197.lean) | `19ae9edb680369602908217c070fd66b98af7b9874cc319478d2e9bff985481d` |

Revision `ac7eed5fbdeffde09e9a2c49c6b1f482f38d2eb2` fixes the proof inputs. The [distribution manifest](../DISTRIBUTION.sha256) covers all tracked files except itself. A digest can detect changes relative to a known snapshot. It does not establish authorship or prove the theorem.

## Distribution boundary

The 5,108 proof inputs in the formal manifest are byte-for-byte copies. They include the full 5,084-module Lean source graph, dependency pins and the build, inspection and replay programs. The formal manifest is the subset of the original manifest covering those files. The original verifier recognizes source-only operation when the historical specification and evidence directories are absent. It still checks the pinned hashes, every module and all imports in the project graph. The extra whole-archive specification and history audit is outside this distribution. Original path strings in `graph.json` are identifiers for provenance. The verifier resolves module names under `formal/clean/src`.

The [origin table](../records/origin.tsv) gives original and distributed hashes for 200 further files. Paths in selected logs have been shortened to remove machine-specific home, project and temporary toolchain names. The optional `large_sources.py` locates its generator set by the presence of the terminal directory. Only that path-selection test was adapted. The proof verifier and the generator drivers are unchanged. The [generator inventory](../formal/LARGE.md) is preserved in its original language.

Historical prompts, scratch work, machine-local build logs and compiled objects are omitted. Upstream dependencies are obtained separately from the [lock file](../formal/clean/lake-manifest.json). This is a paper and proof distribution, not a complete reproduction of the internal research archive.

## Evidence for this edition

- [Replay](../records/original/replay.txt), [empty environment](../records/original/zero.txt), [reconstructed names](../records/original/zero-names.txt), [inventory](../records/clean-check/inventory.txt) and [trace](../records/clean-check/trace.txt) are **historical** records from the originating machine. The inventory and reconstruction use different counts because some declarations are added in groups. The integrity script checks inclusion of all reachable names.
- [Reduced check](../records/checks/reduced.txt), [recorded large-source comparison](../records/checks/large.txt), [quick algebra](../records/checks/quick.txt), [symbolic calculations](../records/checks/algebra.txt), [companion Lean checks](../records/checks/companion-lean.txt), [index checks](../records/checks/index-local.txt) and [archive test](../records/checks/export.txt) document the checks on this distribution. The journal-style revision retains the original formal sources, companion proofs, algebra files and their run records. It rebuilds the article, bibliography, label index and ancillary archive. The companion proofs used an existing pinned build on the originating machine. These checks do not constitute another full rebuild or an independent host verification.
- [Companion logs](../records/companion) have machine paths removed. The article-specific drivers in `companion/` use local relative paths. The comparison circuit in `v1_depth.py` contains the part needed to generate the rows. `common_rows.txt` is the decompressed logarithmic table for a second calculation of the fourth observation. Some computations share inputs and routines. Agreement alone is not a claim of independent reproduction.
- The [reference ledger](../records/checks/references.tsv) gives the DOI or preprint URL of each work cited. The [literature guide](CONTEXT.md) distinguishes the background literature from the inputs to the proof. The paper includes a disclosure of computational assistance. The mathematical interpretation and the written proofs remain subject to review.
