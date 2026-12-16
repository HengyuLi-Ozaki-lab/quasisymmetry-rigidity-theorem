import Relation51

/-! Algebraicity and tangency on the same velocity branch. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

variable (h : Ready u m) {O : ValuationSubring K}

theorem poly_mem {A : Subring K} {y : K} (hy : y ∈ A) : polyG y ∈ A := by
  have n (i : ℕ) : (i:K) ∈ A := natCast_mem A i
  unfold polyG
  exact A.sub_mem (A.add_mem (A.add_mem (A.sub_mem
    (A.mul_mem (n 4) (A.pow_mem hy 4)) (A.mul_mem (n 17) (A.pow_mem hy 3)))
    (A.mul_mem (n 27) (A.pow_mem hy 2))) (A.mul_mem (n 3) hy)) (n 25)

theorem velocity_algebraic (branch : VelocityThree h) :
    IsAlgebraic (IntermediateField.adjoin (Coefficients h) {(X h)⁻¹}) (polyG (accel h)) := by
  let D := IntermediateField.adjoin ℂ (Set.range ![k h,W h,X h])
  let S := IntermediateField.adjoin (Coefficients h) {(X h)⁻¹}
  let T := S.restrictScalars ℂ
  have up (v : K) (hv : v ∈ Coefficients h) : v ∈ T :=
    S.algebraMap_mem (⟨_,hv⟩ : Coefficients h)
  have le : D ≤ T := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact up _ (coeff_coords h).1
    · exact up _ (coeff_coords h).2.1
    · have tt : (X h)⁻¹ ∈ S := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
      have tt' := inv_mem tt
      rw [inv_inv] at tt'
      exact tt'
  have mem : accel h ∈ intrinsic h := by
    have hk : k h ∈ intrinsic h := (seeds δ (k h) (j h) 0).1
    have dx : X h ∈ intrinsic h := div_mem (seeds δ (k h) (j h) 1).1 hk
    exact div_mem (mul_mem (mul_mem (pow_mem (inv_mem dx) _) (pow_mem (one_mem _) _))
      (seeds δ (k h) (j h) 2).1) hk
  have eq : IsAlgebraic D (polyG (accel h)) :=
    branch.2.2.2.2.2.1 _ (poly_mem (A:=(intrinsic h).toSubalgebra.toSubring) mem)
  letI : Algebra D T := (IntermediateField.inclusion le).toAlgebra
  haveI : IsScalarTower D T K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact eq.tower_top T

theorem speed_parameter (nz : X h ≠ 0) : δ ((X h)⁻¹) = 1-accel h := by
  have kn : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have dk : δ (k h) ≠ 0 := fun e => nz (by unfold X;rw [e,zero_div])
  rw [Derivation.leibniz_inv,smul_eq_mul,neg_mul]
  change -((X h)⁻¹ ^ 2 * δ (X h)) = 1-((X h)⁻¹ ^2 * 1^1 * δ (δ (k h)) / k h)
  unfold X
  rw [deriv_div δ _ _ kn]
  field_simp (disch := norm_num [kn,dk]) [kn,dk]
  ring

def StableSpeed (O : ValuationSubring K) : Prop :=
  ∃ A : Subring K, (∀ x ∈ Coefficients h, x ∈ A) ∧ (∀ x ∈ A, x ∈ O) ∧
    (X h)⁻¹ ∈ A ∧ accel h ∈ A ∧ ∀ x ∈ A, (X h)⁻¹*δ x ∈ A

theorem stable_data (branch : VelocityThree h) (out : X h ∉ O)
    (zero : Reduces O (polyG (accel h)) 0) (stable : StableSpeed h O) :
    TangentData O (X h)⁻¹ (polyG (accel h)) := by
  have nz : X h ≠ 0 := by rintro h0;exact out (h0.symm ▸ O.zero_mem)
  obtain ⟨A,base,le,ht,hr,d⟩ := stable
  exact from_algebraic A (F:=↥(Coefficients h)) (fun x => base x x.property) le ht
    (inv_ne_zero nz) (poly_mem hr) d (by rw [speed_parameter h nz];exact A.sub_mem A.one_mem hr)
    zero (velocity_algebraic h branch)

end QSR.Integration.Ord.AxisField.Lower
