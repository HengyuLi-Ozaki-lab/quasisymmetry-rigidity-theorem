import FrontFlux18
import NormalBand18

/-! The angular coefficient of the rotation is intrinsic on a level.
When the given generator pairing vanishes it has a strict, uniform sign
on a smaller band for every continuous choice of the dual covector. -/
noncomputable section
namespace QSR.DC
open QSR.Target QSR.LocalJet QSR.GradedFront QSR.Rotation QSR.RotationVariation
open QSR.FluxTransport Matrix Filter Set
open scoped ContDiff Topology
open private parallel_of_cross_zero from QSR.Release2.a1.flux_coefficient

variable {Ω : Set V} {B u : Target.Field} {p ψ : Scalar} {a o w : V} {α : ℝ}
  (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
  (side : LowerSide Ω B ψ a o α w)
include ho he hq side

theorem front_angle_K (x : V) (hx : x ∈ level Ω ψ w) (L : V →L[ℝ] ℝ)
    (b : L (B x) = 1) (v : L (u x) = 0) :
    L (K a o x) = (B x ⬝ᵥ K a o x -
      rotationFluxCoefficient B ψ a o x * (B x ⬝ᵥ u x)) / strength B x := by
  obtain ⟨_,inside,reg⟩ := tokamak_regular_level_geometry ho hq.flux side.inside side.regular
  let A := rotationFluxCoefficient B ψ a o x
  have factor := rotationFluxCoefficient_factor (reg x hx)
    (hq.flux.fieldTangent x (inside hx)) (front_trace ho he hq side x hx).2.1
  have zero : B x ×₃ (K a o x - A • u x) = 0 := by
    rw [map_sub,map_smul,hq.crossEq x (inside hx),factor,sub_self]
  obtain ⟨r,eq⟩ := parallel_of_cross_zero (he.nonzero x hx.1) zero
  have c := congrArg L eq
  rw [map_smul,map_sub,map_smul,b,v,smul_eq_mul,smul_eq_mul,mul_one,mul_zero,sub_zero] at c
  rw [← c,strength,eq_div_iff (dotProduct_self_eq_zero.not.mpr (he.nonzero x hx.1))]
  have t := congrArg (fun y : V => B x ⬝ᵥ y) eq
  simp only [dotProduct_sub,dotProduct_smul,smul_eq_mul] at t
  exact t

theorem front_angle_zeroC (hz : B w ⬝ᵥ u w = 0)
    (x : V) (hx : x ∈ level Ω ψ w) (L : V →L[ℝ] ℝ)
    (b : L (B x) = 1) (v : L (u x) = 0) :
    L (K a o x) = (B x ⬝ᵥ K a o x) / strength B x := by
  have cx := (strongQS_regular_level_pairing ho he hq side.inside side.regular
    x hx.1 hx.2).trans hz
  rw [front_angle_K ho he hq side x hx L b v,cx,mul_zero,sub_zero]

omit he side in
theorem front_sign_band {f : Scalar} {c : ℝ} (nz : c ≠ 0)
    (cont : ∀ x ∈ level Ω ψ w, ContinuousAt f x) (eq : ∀ x ∈ level Ω ψ w, f x = c) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ R : ℝ, 0 < R ∧
      ∀ r, r < R → ∀ x ∈ band Ω ψ w r, |c| / 2 < s * f x := by
  obtain ⟨s,sign,cs⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s*c = |c| := by
    rcases lt_or_gt_of_ne nz with neg | pos
    · exact ⟨-1,.inr rfl,by rw [neg_one_mul,abs_of_neg neg]⟩
    · exact ⟨1,.inl rfl,by rw [one_mul,abs_of_pos pos]⟩
  let G := {x : V | |c| / 2 < s * f x}
  have inc : level Ω ψ w ⊆ interior G := by
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    exact continuousAt_const.eventually_lt (continuousAt_const.mul (cont x hx))
      (show |c| / 2 < s * f x by rw [eq x hx,cs]; exact half_lt_self (abs_pos.mpr nz))
  obtain ⟨R,pos,all⟩ := narrow_bands ho hq.flux isOpen_interior inc
  exact ⟨s,sign,R,pos,fun r hr x hx => show x ∈ G from interior_subset (all r hr hx)⟩

theorem front_angle_band (an : a ≠ 0) (h0 : constant Ω ψ (strength B) w)
    (h1 : constant Ω ψ (normalJet ψ (strength B) 1) w) (hz : B w ⬝ᵥ u w = 0)
    (L : V → V →L[ℝ] ℝ) (cont : ∀ x ∈ level Ω ψ w, ContinuousAt L x)
    (b : ∀ x ∈ level Ω ψ w, L x (B x) = 1) (v : ∀ x ∈ level Ω ψ w, L x (u x) = 0) :
    let c := (B w ⬝ᵥ K a o w) / strength B w
    c ≠ 0 ∧ (∀ x ∈ level Ω ψ w, L x (K a o x) = c) ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ R : ℝ, 0 < R ∧
        ∀ r, r < R → ∀ x ∈ band Ω ψ w r, |c| / 2 < s * L x (K a o x) := by
  intro c
  have nz : c ≠ 0 := div_ne_zero
    (front_pairing_ne_two ho he hq side an h0 h1 w ⟨subset_closure side.inside,rfl⟩)
    (dotProduct_self_eq_zero.not.mpr (he.nonzero w (subset_closure side.inside)))
  have center (x : V) (hx : x ∈ level Ω ψ w) : L x (K a o x) = c := by
    have eq : B x ⬝ᵥ K a o x = B w ⬝ᵥ K a o w := front_pairing ho he hq side x hx
    rw [front_angle_zeroC ho he hq side hz x hx _ (b x hx) (v x hx),h0 x hx,eq]
  have ck : Continuous (K a o) := (crossCLM a).continuous.comp (continuous_id.sub continuous_const)
  exact ⟨nz,center,front_sign_band ho hq (f:=fun x => L x (K a o x)) nz
    (fun x hx => continuous_dual_apply (cont x hx) ck.continuousAt) center⟩

end QSR.DC
