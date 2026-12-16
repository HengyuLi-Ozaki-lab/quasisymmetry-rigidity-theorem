import TransferW1c
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {ε : K} {e : O}

theorem baseW1c : IntermediateField.adjoin ℂ (Set.range ![k h,X h]) =
    (IntermediateField.adjoin (IntermediateField.adjoin ℂ ({k h} : Set K))
      {(X h)⁻¹}).restrictScalars ℂ := by
  let E := IntermediateField.adjoin ℂ ({k h} : Set K)
  let L := IntermediateField.adjoin ℂ (Set.range ![k h,X h])
  let S := IntermediateField.adjoin E {(X h)⁻¹}
  have em : E ≤ S.restrictScalars ℂ :=
    fun z hz => S.algebraMap_mem (⟨z,hz⟩ : E)
  have gen (i : Fin 2) : ![k h,X h] i ∈ L :=
    IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)
  have el : E ≤ L :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (gen 0))
  have mk : k h ∈ E := IntermediateField.mem_adjoin_simple_self _ _
  have mx : X h ∈ L := gen 1
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact em mk
    · have ht : (X h)⁻¹ ∈ S := IntermediateField.mem_adjoin_simple_self _ _
      have v := S.inv_mem ht
      rw [inv_inv] at v
      exact v
  · intro z hz
    obtain ⟨p,q,rfl⟩ := (IntermediateField.mem_adjoin_simple_iff E (α:=(X h)⁻¹) z).mp hz
    exact div_mem (eval_in el (inv_mem mx) p) (eval_in el (inv_mem mx) q)

theorem all_logsW1c (rows : FieldRows h r) (curve : CurveFastW1b h) (fast : FastTwo h (k h) (X h))
    (inc : ∀ z ∈ Positions h, z ∈ O) (out : X h ∉ O) :
    ∀ z ∈ intrinsic h, (δ (k h))⁻¹ * δ z / z ∈ O := by
  let E := IntermediateField.adjoin ℂ ({k h} : Set K)
  have mk := (positions_mem h).1
  have le : E ≤ Positions h :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr mk)
  have de : ∀ z ∈ E, (δ (k h))⁻¹ * δ z ∈ O := by
    intro z hz
    rw [← div_eq_inv_mul]
    exact inc _ (curve.1 z (le hz))
  have nx : X h ≠ 0 := by intro hz; apply out;rw [hz];exact O.zero_mem
  have dk : δ (k h) ≠ 0 := (div_ne_zero_iff.mp nx).1
  have nk := inc_ne (curvature_nonzero h)
  have eq : (δ (k h))⁻¹ * δ ((X h)⁻¹) / (X h)⁻¹ =
      (k h)⁻¹-δ^[2] (k h) / (δ (k h))^2 := by
    change (δ (k h))⁻¹ * δ ((X h)⁻¹) / (X h)⁻¹ =
      (k h)⁻¹-δ (δ (k h)) / (δ (k h))^2
    rw [X,inv_div,deriv_div δ _ _ dk]
    field_simp [show k h ≠ 0 from nk,dk]
    ring
  have dt : (δ (k h))⁻¹ * δ ((X h)⁻¹) / (X h)⁻¹ ∈ O := by
    rw [eq]
    exact O.sub_mem (inc _ (inv_mem mk)) (accelerationW1c h r rows curve inc out)
  obtain ⟨u,one,_,s⟩ := pole_inverse out
  have small : Reduces O (X h)⁻¹ 0 := ⟨u,eq_inv_of_mul_eq_one_left one,s⟩
  exact finite_extension67 (X h)⁻¹ (fun _ hz => inc _ (le hz)) (inv_ne_zero nx)
    small dt de (baseW1c h) fast.2.2.2

def ClockW1c : Prop :=
  ∀ O : ValuationSubring K, (∀ z ∈ Positions h, z ∈ O) → X h ∉ O →
    (∀ z ∈ intrinsic h, (δ (k h))⁻¹ * δ z / z ∈ O) ∧
    ∀ n : ℕ, ((δ (k h))⁻¹)^n * δ^[n] (k h) ∈ O ∧ ((δ (k h))⁻¹)^n * δ^[n] (j h) ∈ O

theorem clockW1c (rows : FieldRows h r) (curve : CurveFastW1b h)
    (fast : FastTwo h (k h) (X h)) : ClockW1c h := by
  intro O inc out
  have bound := all_logsW1c h r rows curve fast inc out
  refine ⟨bound,?_⟩
  intro n
  have it (z : K) (im : z ∈ intrinsic h) (zm : z ∈ Positions h) :
      ((δ (k h))⁻¹)^n * δ^[n] z ∈ O := by
    by_cases nz : z = 0
    · rw [nz]
      have zz : δ^[n] 0 = 0 := by
        induction n with
        | zero => rfl
        | succ i ih => rw [Function.iterate_succ_apply',ih,map_zero]
      rw [zz,mul_zero]
      exact O.zero_mem
    have v := iterate69 (intrinsic_stable h) bound im n
    rw [← div_mul_cancel₀ (((δ (k h))⁻¹)^n * δ^[n] z) nz]
    exact O.toSubring.mul_mem v (inc _ zm)
  obtain ⟨mk,mw⟩ := positions_mem h
  exact ⟨it _ (intrinsic_jets h 0).1 mk,it _ (intrinsic_jets h 0).2 (shear_first h mk mw).1⟩

end QSR.Integration.Ord.AxisField.Lower
