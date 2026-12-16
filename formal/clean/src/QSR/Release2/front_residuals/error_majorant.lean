import QSR.Release2.front_coordinates.physical_crossing
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
namespace QSR.FrontResidual
open QSR.Target QSR.LocalJet QSR.FrontCarleman QSR.FrontCarleman.Smooth
open Set Filter Metric
open scoped Topology ContDiff

/-- A single smooth compact physical amplitude, uniformly serving all error rows
and all points. There is no need to take a possibly nonsmooth square root of a sum. -/
theorem common_low_error (φ : Smooth) {K : Set V} (compact : IsCompact K) {b₀ b₁ : ℝ} (gap : b₀<b₁)
    (M : ℝ) :
    ∃ e : Smooth,e.CS ∧ (∀ x,b₁≤φ x → e x=0) ∧ ∀ z : V→ℝ,
      (∀ x,z x≤M) → (∀ x,z x>0 → x∈K ∧ φ x≤b₀) → ∀ x,z x≤(e x)^2 := by
  obtain ⟨R,ins⟩ := compact.isBounded.subset_ball (0:V)
  let d := |R|+1
  have dp : 0<d := by dsimp [d]; positivity
  let bump : ContDiffBump (0:V) := ⟨d,2*d,dp,by linarith⟩
  let gate : Smooth := ⟨fun x => Real.smoothTransition ((b₁-φ x)/(b₁-b₀)),
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub φ.regular).div_const _)⟩
  let ballCut : Smooth := ⟨bump,bump.contDiff⟩
  let e := ballCut*(cn (M+1)*gate)
  have cs : CS ballCut := bump.hasCompactSupport
  refine ⟨e,CS_mul_right cs,?_,?_⟩
  · intro x hx
    have gw : gate x=0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hx) (sub_pos.mpr gap).le)
    simp [e,mul_val,gw]
  · intro z bound support x
    by_cases h : 0<z x
    · obtain ⟨ix,low⟩ := support x h
      have bo : ballCut x=1 := bump.one_of_mem_closedBall (ball_subset_closedBall
        (ball_subset_ball (show R≤d by dsimp [d]; linarith [le_abs_self R]) (ins ix)))
      have gw : gate x=1 := Real.smoothTransition.one_of_one_le <|
        (le_div_iff₀ (sub_pos.mpr gap)).mpr (by linarith)
      simp only [e,mul_val,cn_val,bo,gw,mul_one,one_mul]
      nlinarith only [bound x,sq_nonneg (M+1/2)]
    · exact (le_of_not_gt h).trans (sq_nonneg _)

/-- For finite continuous error densities with known compact support, the compact
set and uniform upper bound used in the construction are obtained internally. -/
theorem finite_low_errors {ι : Type*} [Fintype ι] (φ : Smooth) {b₀ b₁ : ℝ} (gap : b₀<b₁)
    (z : ι→V→ℝ) (cont : ∀ i,Continuous (z i)) (comp : ∀ i,HasCompactSupport (z i))
    (low : ∀ i x,0<z i x → φ x≤b₀) :
    ∃ e : Smooth,e.CS ∧ (∀ x,b₁≤φ x → e x=0) ∧ ∀ i x,z i x≤(e x)^2 := by
  classical
  let K := ⋃ i,tsupport (z i)
  have ck : IsCompact K := isCompact_iUnion comp
  choose M cap using fun i => ck.exists_bound_of_continuousOn (cont i).continuousOn
  let A := ∑ i,|M i|
  have an : 0≤A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨e,ce,ge,dom⟩ := common_low_error φ ck gap A
  have member {i x} (h : 0<z i x) : x∈K := mem_iUnion.mpr ⟨i,subset_tsupport _ h.ne'⟩
  refine ⟨e,ce,ge,fun i => dom (z i) (fun x => ?_) (fun x h => ⟨member h,low i x h⟩)⟩
  by_cases h : 0<z i x
  · exact (le_abs_self _).trans (((cap i x (member h)).trans (le_abs_self _)).trans
      (Finset.single_le_sum (s:=Finset.univ) (f:=fun j => |M j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  · exact (le_of_not_gt h).trans an

theorem low_plateau (φ : Smooth) {K : Set V} (compact : IsCompact K) {b₀ b₁ M : ℝ}
    (gap : b₀<b₁) (nonneg : 0≤M) :
    ∃ e : Smooth,e.CS ∧ (∀ x,b₁≤φ x → e x=0) ∧ ∀ x∈K,φ x≤b₀ → M≤(e x)^2 := by
  classical
  obtain ⟨e,ce,van,dom⟩ := common_low_error φ compact gap M
  let z (x : V) := if x∈K ∧ φ x≤b₀ then M else 0
  have bound (x : V) : z x≤M := by by_cases h : x∈K ∧ φ x≤b₀ <;> simp [z,h,nonneg]
  have support (x : V) (h : 0<z x) : x∈K ∧ φ x≤b₀ := by
    by_contra no
    simp [z,no] at h
  exact ⟨e,ce,van,fun x hx low => by simpa [z,hx,low] using dom z bound support x⟩

#print axioms low_plateau
#print axioms finite_low_errors
end QSR.FrontResidual
