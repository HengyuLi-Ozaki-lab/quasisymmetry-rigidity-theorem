import Assembly23
import Assembly24

/-! Exact reduction to the magnetic axis of the original input.
The negative alternative also retains the full physical input. -/
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet QSR.AxisData Ord
variable {Ω : Set V} {B u : Target.Field} {p ψ : Scalar}

theorem output_iff_round (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p ψ u) :
    (∃ χ U, StrongQS Ω B p χ U ∧ Killing Ω U) ↔ Round Ω ψ := by
  constructor
  · rintro ⟨χ,U,q,hk⟩
    exact killing_output_axis_is_circle ho he hq q hk
  · exact DC.Rate.circle Ω B p ψ u ho he hq

theorem failure_iff_measured (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p ψ u) :
    (¬ ∃ χ U, StrongQS Ω B p χ U ∧ Killing Ω U) ↔ MarkedFailure Ω B p ψ u :=
  (not_congr (output_iff_round ho he hq)).trans (nonround_iff_measured ho he hq)

theorem conjectureA_iff_round : QSR.Target.ConjectureA ↔ Axis :=
  conjectureA_iff_axis_circle.trans ⟨And.left,fun ax => ⟨ax,DC.Rate.circle⟩⟩

theorem conjectureA_iff_no_branches : QSR.Target.ConjectureA ↔ NoBranches :=
  conjectureA_iff_round.trans axis_iff_branches

theorem conjectureA_of_no_branches (no : NoBranches) : QSR.Target.ConjectureA :=
  conjectureA_of_zero no DC.Rate.all_zero_windows

theorem counterexample_iff_measured : (¬ QSR.Target.ConjectureA) ↔
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ MarkedFailure Ω B p ψ u := by
  constructor
  · intro no
    by_contra absent
    apply no
    rintro O F P dom eq ⟨f,v,q⟩
    by_contra fail
    exact absent ⟨O,F,P,f,v,dom,eq,q,(failure_iff_measured dom eq q).mp fail⟩
  · rintro ⟨O,F,P,f,v,dom,eq,q,meas⟩ claim
    exact (failure_iff_measured dom eq q).mpr meas (claim O F P dom eq ⟨f,v,q⟩)

end QSR.Integration
