import Cost22

/-! Continuity on the fixed physical band. The coefficient has no factor
of the inverse normal derivative. Forcing uses its nonzero lower bound. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.Target QSR.LocalJet QSR.FrontCarleman QSR.Rotation QSR.RotationVariation
open QSR.TransverseFlux QSR.FluxTransport QSR.TokamakMeridionalObstruction
open QSR.FrontCramer.Turn Set Filter
open scoped ContDiff Topology
open private act_smooth from QSR.Release2.a3_turn.turn_intrinsic

variable {Ω W Z : Set V} {B u : Target.Field} {p ψ : Scalar} {a o x w : V}
    {α β s R r l ε : ℝ} {q χ : Smooth}

theorem pair_reg (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (ix : x ∈ Ω) : ContDiffAt ℝ ∞ (pairing B u) x :=
  (dotCLM.contDiff.contDiffAt.comp x (smoothAt_of_near he.smoothB (subset_closure ix))).clm_apply
    (smoothAt_of_near hq.smoothU (subset_closure ix))

theorem drift_reg (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (ix : x ∈ Ω) (reg : grad ψ x ≠ 0) : ContDiffAt ℝ ∞ (drift B u ψ) x := by
  have sb := smoothAt_of_near he.smoothB (subset_closure ix)
  have sh : ContDiffAt ℝ ∞ (strength B) x :=
    (dotCLM.contDiff.contDiffAt.comp x sb).clm_apply sb
  exact (act_smooth (frame_smooth he hq ix reg).2 (pair_reg he hq ix)).add
    (sh.mul (e_smooth he hq ix reg))

theorem forcing_reg (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (ix : x ∈ Ω) (reg : grad ψ x ≠ 0) (nz : j B p ψ x ≠ 0) (a o : V) :
    ContDiffAt ℝ ∞ (forcing B u p ψ a o) x := by
  have sp := pair_reg he hq ix
  have su := smoothAt_of_near hq.smoothU (subset_closure ix)
  have sU := smooth_corrected he a o ix
  have ss := S_smooth ho he hq ix reg nz a o
  have cor : ContDiffAt ℝ ∞ (correction B u p ψ a o) x :=
    (sp.mul ((dualB_smooth hq ix reg).clm_apply sU)).sub
      ((dotCLM.contDiff.contDiffAt.comp x su).clm_apply sU)
  exact ((sp.mul (act_smooth (frame_smooth he hq ix reg).2 ss)).sub
    ((drift_reg he hq ix reg).mul ss)).sub cor

variable (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (fb : FrontBand Ω B u (signedNormal ψ w α) p ψ a o w α β s R)
    (prep : PreparedPair Ω W Z B u p ψ a o w l r ε q χ) (hR : r < R)

include he hq prep in
theorem coefficient_cont : ContinuousOn (coefficient B u ψ) (band Ω ψ w r) := by
  intro x hx
  have ix := prep.within hx
  have reg := prep.regular x hx
  have h := (frame_smooth he hq ix reg).2
  have d (i : Idx) : ContinuousAt (fun y => fieldJet (fluxNormal ψ) y i i) x :=
    (continuous_apply i).continuousAt.comp
      ((h.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).continuousAt
  have tr : ContinuousAt (divergence (fluxNormal ψ)) x := by
    change ContinuousAt (fun y => (fieldJet (fluxNormal ψ) y).trace) x
    simp only [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_three]
    exact ((d 0).add (d 1)).add (d 2)
  have sb := smoothAt_of_near he.smoothB (subset_closure ix)
  have sh : ContDiffAt ℝ ∞ (strength B) x :=
    (dotCLM.contDiff.contDiffAt.comp x sb).clm_apply sb
  have sp := pair_reg he hq ix
  exact (((sp.continuousAt.mul tr).add
    (continuousAt_const.mul (act_smooth h sp).continuousAt)).add
    (sh.mul (e_smooth he hq ix reg)).continuousAt).continuousWithinAt

include ho he hq fb prep hR in
theorem forcing_cont : ContinuousOn (forcing B u p ψ a o) (band Ω ψ w r) :=
  fun x hx => (forcing_reg ho he hq (prep.within hx) (prep.regular x hx)
    (fb.j_ne hR hx) a o).continuousAt.continuousWithinAt

include ho he hq fb prep hR in
theorem S_cont : ContinuousOn (S B p ψ a o) (band Ω ψ w r) :=
  fun x hx => (S_smooth ho he hq (prep.within hx) (prep.regular x hx)
    (fb.j_ne hR hx) a o).continuousAt.continuousWithinAt

end QSR.DC.Rate
