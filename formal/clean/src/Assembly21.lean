import Balance21
import Error21

/-! Exact signed weighted identity with a uniform cutoff error.
The angle defect e is retained in coefficient and forcing. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.Target QSR.LocalJet QSR.FrontCarleman QSR.RotationVariation
open QSR.TransverseFlux QSR.TokamakMeridionalObstruction QSR.GradedFront
open Set Filter MeasureTheory Matrix
open scoped Topology ContDiff
set_option maxHeartbeats 1400000

variable {Ω W Z : Set V} {B u : Target.Field} {p ψ : Scalar} {a o x w : V}
    {α β s R r l ε : ℝ} {q χ : Smooth}
variable (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (side : LowerSide Ω B ψ a o α w)
    (fb : FrontBand Ω B u (signedNormal ψ w α) p ψ a o w α β s R)
    (prep : PreparedPair Ω W Z B u p ψ a o w l r ε q χ)
    (hr : 0 < r) (hR : r < R) (small : r < |ψ w-α|) (hl : 0 < l)
    (zo : IsOpen Z)
    (phase : ∀ x ∈ Z, q x = Real.exp (-l*(orientation ψ w α*(ψ x-ψ w))))

include ho he hq fb prep hR zo phase in
theorem balance (t b : ℝ) (hx : x ∈ band Ω ψ w r) :
    bulk B u p ψ a o w α l t b q χ x =
      Real.exp (t * tag q b x) * trunc B u p ψ a o χ x -
        divergence (weightedFlux B u p ψ a o t b q χ) x := by
  unfold weightedFlux
  rw [weight_div he hq fb hR prep zo phase hx t b,
    flux_div ho he hq (prep.within hx) (prep.regular _ hx) (fb.j_ne hR hx)]
  unfold bulk trunc
  ring

include ho he hq fb prep hR zo phase in
theorem weighted_identity (t : ℝ) :
    IntegrableOn (bulk B u p ψ a o w α l t (baseline l r) q χ) (band Ω ψ w r) ∧
    (∫ x in band Ω ψ w r, bulk B u p ψ a o w α l t (baseline l r) q χ x) =
      ∫ x in band Ω ψ w r, Real.exp (t * tag q (baseline l r) x) * trunc B u p ψ a o χ x := by
  let b := baseline l r
  let err : Scalar := fun x => Real.exp (t * tag q b x) * trunc B u p ψ a o χ x
  let v := divergence (weightedFlux B u p ψ a o t b q χ)
  have eq : bulk B u p ψ a o w α l t b q χ =ᵐ[volume.restrict (band Ω ψ w r)]
      fun x => err x - v x :=
    (ae_restrict_mem prep.compact.measurableSet).mono fun _ hx =>
      balance ho he hq fb prep hR zo phase t b hx
  obtain ⟨iv,z⟩ := weighted_zero he hq fb hR prep t b
  have ie : IntegrableOn err (band Ω ψ w r) := trunc_int he hq fb prep hR t
  refine ⟨(ie.sub iv).congr eq.symm,?_⟩
  exact (integral_congr_ae eq).trans ((integral_sub ie iv).trans (by rw [z,sub_zero]))

include ho he hq side fb prep hr hR small hl zo phase in
theorem uniform_balance :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 ≤ t →
      |∫ x in band Ω ψ w r, bulk B u p ψ a o w α l t (baseline l r) q χ x| ≤ A := by
  obtain ⟨A,pos,est⟩ := trunc_integral_bound ho he hq side fb prep hr hR small hl phase
  refine ⟨A,pos,fun t ht => ?_⟩
  rw [(weighted_identity ho he hq fb prep hR zo phase t).2]
  exact est t ht

end QSR.DC.Rate
