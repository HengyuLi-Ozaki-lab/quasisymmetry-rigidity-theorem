import PairSign24

/-! A common coefficient on the selected compact band. The lower bound
on the signed ratio uses no new restriction on the width. The magnetic
derivative bound only inverts the sign of the flux defect, and remains
valid even when the pairing vanishes on the whole band. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.Target QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FrontCarleman
open QSR.TransverseFlux QSR.TokamakMeridionalObstruction QSR.FluxTransport
open Set Filter Matrix
open scoped ContDiff Topology
set_option maxHeartbeats 1200000

variable {Ω W Z : Set V} {B u : Target.Field} {p ψ : Scalar} {a o x w : V}
    {α β s R r l ε : ℝ} {q χ : Smooth}

theorem magnetic_delta_sq (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p ψ u) (ix : x ∈ Ω) (a o : V) :
    act B (δ ψ a o) x ^ 2 ≤ ‖fderiv ℝ ψ x‖ ^ 2 * ‖corrected (K a o) B p x‖ ^ 2 := by
  rw [δ,MagneticCrossing.flux_defect_along_B ho he hq ix a o,neg_sq,eval_grad]
  exact dual_sq_le _ _

theorem pair_bounds (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (fb : FrontBand Ω B u (signedNormal ψ w α) p ψ a o w α β s R)
    (prep : PreparedPair Ω W Z B u p ψ a o w l r ε q χ) (hR : r < R)
    (nz : pairing B u w = 0) :
    ∃ d M σ : ℝ, 0 < d ∧ 1 ≤ M ∧ (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ band Ω ψ w r,
        d ≤ σ * (k u ψ a o x / j B p ψ x) ∧
        |k u ψ a o x / j B p ψ x| ≤ M ∧
        act B (δ ψ a o) x ^ 2 ≤ M * ‖corrected (K a o) B p x‖ ^ 2 := by
  let L := band Ω ψ w r
  let c := fun x => k u ψ a o x / j B p ψ x
  obtain ⟨σ,sign,pos⟩ := pair_sign ho he hq fb prep hR nz
  have cc : ContinuousOn c L := fun x hx =>
    ((k_smooth hq (prep.within hx) (prep.regular x hx) a o).continuousAt.div
      (j_smooth he hq (prep.within hx) (prep.regular x hx)).continuousAt
      (fb.j_ne hR hx)).continuousWithinAt
  have cd : ContinuousOn (fun x => ‖fderiv ℝ ψ x‖ ^ 2) L := fun _ hx =>
    (((smoothAt_of_near hq.flux.smoothFlux hx.1).fderiv_right
      (m:=∞) (by simp)).continuousAt.norm.pow 2).continuousWithinAt
  by_cases ne : L.Nonempty
  · obtain ⟨z,hz,lower⟩ := prep.compact.exists_isMinOn ne
      ((continuousOn_const (c:=σ)).mul cc)
    obtain ⟨K₁,up₁⟩ := prep.compact.bddAbove_image cc.abs
    obtain ⟨K₂,up₂⟩ := prep.compact.bddAbove_image cd
    let M := max 1 (max K₁ K₂)
    refine ⟨σ * c z,M,σ,pos z hz,le_max_left ..,sign,?_⟩
    intro x hx
    have b₁ : |c x| ≤ M := (up₁ ⟨x,hx,rfl⟩).trans
      ((le_max_left K₁ K₂).trans (le_max_right ..))
    have b₂ : ‖fderiv ℝ ψ x‖ ^ 2 ≤ M := (up₂ ⟨x,hx,rfl⟩).trans
      ((le_max_right K₁ K₂).trans (le_max_right ..))
    exact ⟨lower hx,b₁,(magnetic_delta_sq ho he hq (prep.within hx) a o).trans
      (mul_le_mul_of_nonneg_right b₂ (sq_nonneg _))⟩
  · exact ⟨1,1,σ,zero_lt_one,le_rfl,sign,fun x hx => (ne ⟨x,hx⟩).elim⟩

end QSR.DC.Rate
