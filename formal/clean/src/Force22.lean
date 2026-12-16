import ForceCont22
import ForceJet22

/-! The physical forcing is a linear expression in the corrected vector
and its normal derivative. All three coefficient covectors depend only on
the fixed fields and their derivatives, independently of the weight. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.Target QSR.LocalJet QSR.FrontCarleman QSR.Rotation QSR.RotationVariation
open QSR.TransverseFlux QSR.FluxTransport QSR.TokamakMeridionalObstruction
open QSR.FrontCramer.Turn Set Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1200000

variable {Ω W Z : Set V} {B u : Target.Field} {p ψ : Scalar} {a o x w : V}
    {α β s R r l ε : ℝ} {q χ : Smooth}

def response (B : Target.Field) (p ψ : Scalar) (x : V) : V →L[ℝ] ℝ :=
  (2 / j B p ψ x) • dotCLM (B x)

def forceValue (B u : Target.Field) (p ψ : Scalar) (x : V) : V →L[ℝ] ℝ :=
  pairing B u x • fderiv ℝ (response B p ψ) x (fluxNormal ψ x) -
    drift B u ψ x • response B p ψ x -
    (pairing B u x • dualB u ψ x - dotCLM (u x))

def forceNormal (B u : Target.Field) (p ψ : Scalar) (x : V) : V →L[ℝ] ℝ :=
  pairing B u x • response B p ψ x

theorem S_response (B : Target.Field) (p ψ : Scalar) (a o : V) :
    S B p ψ a o = fun x => response B p ψ x (corrected (K a o) B p x) := by
  funext x
  change 2 * (B x ⬝ᵥ corrected (K a o) B p x) / j B p ψ x =
    2 / j B p ψ x * (B x ⬝ᵥ corrected (K a o) B p x)
  ring

theorem response_reg (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) (ix : x ∈ Ω)
    (reg : grad ψ x ≠ 0) (nz : j B p ψ x ≠ 0) :
    ContDiffAt ℝ ∞ (response B p ψ) x :=
  (contDiffAt_const.div (j_smooth he hq ix reg) nz).smul
    (dotCLM.contDiff.contDiffAt.comp x (smoothAt_of_near he.smoothB (subset_closure ix)))

theorem force_reg (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) (ix : x ∈ Ω)
    (reg : grad ψ x ≠ 0) (nz : j B p ψ x ≠ 0) :
    ContDiffAt ℝ ∞ (forceValue B u p ψ) x ∧ ContDiffAt ℝ ∞ (forceNormal B u p ψ) x := by
  have sr := response_reg he hq ix reg nz
  have sc := pair_reg he hq ix
  have sv := (sr.fderiv_right (m:=∞) (by simp)).clm_apply (frame_smooth he hq ix reg).2
  have su := dotCLM.contDiff.contDiffAt.comp x (smoothAt_of_near hq.smoothU (subset_closure ix))
  exact ⟨((sc.smul sv).sub ((drift_reg he hq ix reg).smul sr)).sub
    ((sc.smul (dualB_smooth hq ix reg)).sub su),sc.smul sr⟩

theorem forcing_linear (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) (ix : x ∈ Ω)
    (reg : grad ψ x ≠ 0) (nz : j B p ψ x ≠ 0) (a o : V) :
    let U := corrected (K a o) B p
    forcing B u p ψ a o x = forceValue B u p ψ x (U x) +
      forceNormal B u p ψ x (fderiv ℝ U x (fluxNormal ψ x)) := by
  intro U
  have da := (response_reg he hq ix reg nz).differentiableAt (by simp)
  have du := (smooth_corrected he a o ix).differentiableAt (by simp)
  unfold forcing
  rw [S_response,act,fderiv_clm_apply da du]
  change pairing B u x *
    (response B p ψ x (fderiv ℝ U x (fluxNormal ψ x)) +
      fderiv ℝ (response B p ψ) x (fluxNormal ψ x) (U x)) -
      drift B u ψ x * response B p ψ x (U x) -
      (pairing B u x * dualB u ψ x (U x) - dotCLM (u x) (U x)) = _
  simp only [forceValue,forceNormal,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  ring

/-- A common pointwise bound for both response laws. -/
theorem force_bounds (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (fb : FrontBand Ω B u (signedNormal ψ w α) p ψ a o w α β s R)
    (prep : PreparedPair Ω W Z B u p ψ a o w l r ε q χ) (hR : r < R) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ x ∈ band Ω ψ w r,
      S B p ψ a o x ^ 2 ≤ c * ‖corrected (K a o) B p x‖ ^ 2 ∧
      forcing B u p ψ a o x ^ 2 ≤ c * (‖corrected (K a o) B p x‖ ^ 2 +
        jetSq (corrected (K a o) B p) x) := by
  let U := corrected (K a o) B p
  let A := response B p ψ
  let V₀ := forceValue B u p ψ
  let N := fluxNormal ψ
  let V₁ := forceNormal B u p ψ
  let h := fun x => 2 * (‖V₀ x‖^2 + ‖V₁ x‖^2 * (3*‖N x‖)^2)
  have cc : ContinuousOn (fun x => max (‖A x‖^2) (h x)) (band Ω ψ w r) := by
    intro x hx
    have ix := prep.within hx
    have reg := prep.regular x hx
    have nz := fb.j_ne hR hx
    have a := response_reg he hq ix reg nz
    have sn := (frame_smooth he hq ix reg).2
    obtain ⟨v₀,v₁⟩ := force_reg he hq ix reg nz
    have hc : ContinuousAt h x := continuousAt_const.mul
      ((v₀.continuousAt.norm.pow 2).add ((v₁.continuousAt.norm.pow 2).mul
        ((continuousAt_const.mul sn.continuousAt.norm).pow 2)))
    apply ContinuousAt.continuousWithinAt
    exact (a.continuousAt.norm.pow 2).max hc
  obtain ⟨C,bd⟩ := prep.compact.exists_bound_of_continuousOn cc
  refine ⟨max 1 C,le_max_left ..,?_⟩
  intro x hx
  have le : max (‖A x‖^2) (h x) ≤ max 1 C :=
    (le_abs_self _).trans ((show |max (‖A x‖^2) (h x)| ≤ C from bd x hx).trans (le_max_right ..))
  constructor
  · rw [S_response]
    exact (dual_sq_le (A x) (U x)).trans
      (mul_le_mul_of_nonneg_right ((le_max_left ..).trans le) (sq_nonneg _))
  · rw [forcing_linear he hq (prep.within hx) (prep.regular x hx) (fb.j_ne hR hx)]
    exact (force_jet_le (V₀ x) (V₁ x) U x (N x)).trans
      (mul_le_mul_of_nonneg_right ((le_max_right ..).trans le)
        (add_nonneg (sq_nonneg _) (jetSq_nn U x)))

end QSR.DC.Rate
