# Reading the formal argument alongside the article

The [bidirectional index](INDEX.md) maps 167 entries to source locations. Its 113 entries from the theorem's dependency graph have [shortest paths](paths.tsv) from the root. Fifty additional entries describe companion proofs. Four link to templates for generated proofs. The [21 milestone types](../companion/lean/types.txt) show the arguments that survive elaboration.

## Start with the quantifiers

For a fixed domain, magnetic field and scalar pressure, assume at least one strong pair exists. The conclusion asks for a strong pair with zero strain on the **closure**. Read [the actual definitions](../formal/clean/src/QSR/Target.lean) before examining the proof terms. Changing both the generator and the flux label is permitted. A witness with nonzero strain for one choice of generator would not disprove the theorem.

The geometric refinement has a separate proof in [Geometry.lean](../formal/Geometry.lean). For each given input pair, use the existential output to infer roundness of its axis by [the equivalence](../formal/clean/src/Assembly25.lean). Use that circle to construct a [closed rotation output](../formal/clean/src/QSR/Release2/a1/closed_output.lean). Strict monotonicity and a nowhere vanishing derivative guarantee exactly the same leaves, including at the axis and wall. The circle parameter in [Centered](../formal/clean/src/Witness.lean) is the squared radius.

## Follow the two implications

The diagram on page 6 of the [paper](../paper/main.pdf#page=6) is a mathematical outline. It places the two uses of the circularity criterion side by side. The [edge table](../records/clean-check/edges.tsv) records actual declaration dependencies, including structural edges. They should be read in different ways.

| Milestones | Mathematical purpose | What to inspect |
|---|---|---|
| S01–S03 | Identify the intrinsic axis, propagate a rotation from a circle, combine the implications | The Killing output and the input may have different labels. Smooth flatness along a curve requires a continuation argument. |
| S04–S06 | Derive necessary jet equations on a noncircle and pass the exceptional oscillator test | The crossing of a singular coefficient matrix needs a separate argument. Check which quantities are periodic. |
| S07–S09 | Retain the measured data and constrain their differential field | Keeping the physical section fixes profile constants across all places. An isolated formal solution need not correspond to an equilibrium. |
| S10 | Select a case from a hypothetical physical counterexample | [Assembly80](../formal/clean/src/Assembly80.lean), [Select80](../formal/clean/src/Select80.lean) and [Modes80](../formal/clean/src/Modes80.lean) exhibit the disjunction. The proof only needs existence of a selection. |
| S11–S16 | Exclude cases 6, 5, 3, 4, 2 and 1 in the original order | Read the statements with their full witness hypotheses. Table 1 in Section 9 groups them by mathematical case. |
| S17–S20 | Force common and slow local data, transfer the same real constants to one residue field and reject both labels | The maps of constants preserve characteristic zero. Compare [Witness196](../formal/clean/src/Witness196.lean) and [FinalUc](../formal/clean/src/FinalUc.lean). |
| S21 | Recover the exact target | The [root](../formal/clean/src/Witness197.lean) uses the equivalence with the last remaining exclusion. The [direct assembly](../companion/lean/Assembly.lean) instead splits all seven indices. |

## Where the written proof relies on the formal argument

- **Section 7.3.** The lower-dimensional selection includes projection, torsion and nonconstancy conditions. The formal case predicate selects dimension two and dimension at most one before those tests.
- **Section 7.9.** The shorter calculations begin from particular leading data. The formal [selection at a place](../formal/clean/src/Witness171.lean) leads to two alternatives, both rejected in [Witness172](../formal/clean/src/Witness172.lean). Neither published conclusion is conditional on a user-supplied choice of ratio.
- **Section 8.1 and Appendix J.** The orbit argument takes local balances and finite-place tests as inputs, including exclusions of intermediate orders. [Witness192](../formal/clean/src/Witness192.lean) gives simultaneous data after the no-common-pole alternative has been eliminated. The [short proofs](../records/companion/bridge.log) were separately checked at the interface for one of the rates.
- **Section 8.2.** The two-place calculation assumes data from the common and slow poles and shared coefficients. See [Witness193](../formal/clean/src/Witness193.lean), [Witness194](../formal/clean/src/Witness194.lean) and [Witness195](../formal/clean/src/Witness195.lean) for the intervening tests, including the rejection of the third label. [FinalUc](../formal/clean/src/FinalUc.lean) transfers the surviving label and evaluates the original integer certificates. The compact determinant proof has its own [coefficient guide](coefficients.txt).

These references mark where the full exclusions enter. They do not assert that every auxiliary statement in a shorter argument is a literal translation of a Lean theorem. A reader auditing the formal proof can use [Direct.lean](../formal/Direct.lean) to examine the exclusions independently of the paper's shorter algebraic arguments.
