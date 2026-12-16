import Normal18

/-! Pointwise decomposition at any regular interior point. No torus coordinates
are needed for these identities. The normalization dr(N)=1 specifies the
transverse vector. The angular covector is fixed uniquely by N, B and u. -/
noncomputable section
namespace QSR.DC
open QSR.LocalJet QSR.Target QSR.GradedFront QSR.Rotation QSR.RotationVariation
open QSR.FluxTransport QSR.TokamakMeridionalObstruction QSR.FrontCramer
open QSR.FrontCramer.Turn Set Filter Matrix
open scoped Topology ContDiff
open private generator_total from QSR.TransverseFlux
open private total_action from QSR.TokamakRegularInterface

variable {Ω : Set V} {B u : Target.Field} {p ψ : Scalar} {a o w x N : V} {α σ : ℝ}

def signedD (ψ : Scalar) (σ : ℝ) (x : V) : V →L[ℝ] ℝ :=
  σ • fderiv ℝ ψ x

theorem signedD_eq (hf : Flux Ω B p ψ) (ix : x ∈ Ω) (w : V) (σ : ℝ) :
    fderiv ℝ (fun y => σ * (ψ y - ψ w)) x = signedD ψ σ x := by
  have s := (smoothAt_of_near hf.smoothFlux (subset_closure ix)).differentiableAt (by simp)
  exact ((s.hasFDerivAt.sub_const (ψ w)).const_mul σ).fderiv

theorem signedD_B (hf : Flux Ω B p ψ) (ix : x ∈ Ω) (σ : ℝ) : signedD ψ σ x (B x) = 0 := by
  change σ * fderiv ℝ ψ x (B x) = 0
  rw [← eval_grad,hf.fieldTangent x ix,mul_zero]

theorem signedD_u (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p ψ u) (ix : x ∈ Ω) (σ : ℝ) : signedD ψ σ x (u x) = 0 := by
  change σ * fderiv ℝ ψ x (u x) = 0
  rw [(interior_identities ho he hq ix).1,mul_zero]

/-- A transverse vector and the two distinguished fields test any covector. -/
theorem transverse_ext (hq : StrongQS Ω B p ψ u)
    (ix : x ∈ Ω) (unit : signedD ψ σ x N = 1)
    {L R : V →L[ℝ] ℝ} (n : L N = R N) (b : L (B x) = R (B x))
    (v : L (u x) = R (u x)) : L = R := by
  have sur : ∀ y : V, ∃ t : Fin 3 → ℝ, y = t 0 • N + t 1 • B x + t 2 • u x := by
    let A : Matrix (Fin 3) (Fin 3) ℝ := ![N,B x,u x]
    have det : A.det ≠ 0 := by
      rw [show A.det = N ⬝ᵥ (B x ×₃ u x) from (triple_product_eq_det ..).symm,
        hq.crossEq x ix,eval_grad]
      change σ * fderiv ℝ ψ x N = 1 at unit
      exact right_ne_zero_of_mul (ne_zero_of_eq_one unit)
    have onto := Matrix.vecMul_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr det))
    intro y
    obtain ⟨t,rfl⟩ := onto y
    refine ⟨t,?_⟩
    change t ᵥ* A = _
    rw [Matrix.vecMul_eq_sum,Fin.sum_univ_three]
    rfl
  ext y
  obtain ⟨t,rfl⟩ := sur y
  simp only [map_add,map_smul,n,b,v]

def dualB (u : Target.Field) (ψ : Scalar) (x : V) : V →L[ℝ] ℝ :=
  (grad ψ x ⬝ᵥ grad ψ x)⁻¹ • dotCLM (u x ×₃ grad ψ x)

def dualAngle (u : Target.Field) (ψ : Scalar) (σ : ℝ) (x N : V) : V →L[ℝ] ℝ :=
  dualB u ψ x - dualB u ψ x N • signedD ψ σ x

theorem dualAngle_data (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p ψ u) (ix : x ∈ Ω) (reg : grad ψ x ≠ 0)
    (unit : signedD ψ σ x N = 1) :
    dualAngle u ψ σ x N N = 0 ∧ dualAngle u ψ σ x N (B x) = 1 ∧
    dualAngle u ψ σ x N (u x) = 0 := by
  have b : dualB u ψ x (B x) = 1 := by
    change (grad ψ x ⬝ᵥ grad ψ x)⁻¹ * ((u x ×₃ grad ψ x) ⬝ᵥ B x) = 1
    rw [dotProduct_comm (u x ×₃ grad ψ x), triple_product_permutation, triple_product_permutation,
      hq.crossEq x ix,inv_mul_cancel₀ (dotProduct_self_eq_zero.not.mpr reg)]
  have v : dualB u ψ x (u x) = 0 := by
    change (grad ψ x ⬝ᵥ grad ψ x)⁻¹ * ((u x ×₃ grad ψ x) ⬝ᵥ u x) = 0
    rw [dotProduct_comm (u x ×₃ grad ψ x), triple_product_permutation,dot_cross_self,mul_zero]
  simp only [dualAngle,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,unit,signedD_B hq.flux ix,signedD_u ho he hq ix,b,v,mul_one,
    sub_self,mul_zero,sub_zero,and_self]

theorem total_split (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p ψ u) (ix : x ∈ Ω)
    (unit : signedD ψ σ x N = 1) {L : V →L[ℝ] ℝ}
    (n : L N = 0) (b : L (B x) = 1) (v : L (u x) = 0) :
    fderiv ℝ (totalPressure p B) x =
      fderiv ℝ (totalPressure p B) x N • signedD ψ σ x +
      act B (totalPressure p B) x • L := by
  apply transverse_ext hq ix unit
  · simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
      unit,n,mul_one,mul_zero,add_zero]
  · simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
      signedD_B hq.flux ix,b,mul_one,mul_zero,zero_add]
    rfl
  · simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
      signedD_u ho he hq ix,v,mul_zero,add_zero]
    exact generator_total ho he hq ix

theorem total_rotation (he : Equilibrium Ω B p) (ix : x ∈ Ω) (a o : V) :
    act (K a o) (totalPressure p B) x = 2 * (B x ⬝ᵥ corrected (K a o) B p x) :=
  (total_action he ix _).trans ((add_comm ..).trans (scalar_eq_dot he ix a o))

theorem delta_plus_Dk (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p ψ u) (ix : x ∈ Ω)
    (unit : signedD ψ σ x N = 1) {L : V →L[ℝ] ℝ}
    (n : L N = 0) (b : L (B x) = 1) (v : L (u x) = 0)
    (nz : fderiv ℝ (totalPressure p B) x N ≠ 0) (a o : V) :
    σ * act (K a o) ψ x +
      act B (totalPressure p B) x / fderiv ℝ (totalPressure p B) x N * L (K a o x) =
    2 * (B x ⬝ᵥ corrected (K a o) B p x) / fderiv ℝ (totalPressure p B) x N := by
  have split := DFunLike.congr_fun (total_split ho he hq ix unit n b v) (K a o x)
  change act (K a o) (totalPressure p B) x =
    fderiv ℝ (totalPressure p B) x N * (σ * act (K a o) ψ x) +
      act B (totalPressure p B) x * L (K a o x) at split
  rw [← total_rotation he ix a o,split]
  field_simp
  ring

end QSR.DC
