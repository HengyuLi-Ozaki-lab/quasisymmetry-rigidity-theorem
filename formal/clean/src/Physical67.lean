import Base67
/-! The measured rational base at the curvature pole. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 270000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {μ : K}

theorem physical_eq67 :
    Coefficients h =
      (IntermediateField.adjoin (IntermediateField.adjoin ℂ (Set.range ![W h,U h]))
        {(k h)⁻¹}).restrictScalars ℂ := by
  let E := IntermediateField.adjoin ℂ (Set.range ![W h,U h])
  let S := IntermediateField.adjoin E {(k h)⁻¹}
  have gen (i : Fin 2) : ![W h,U h] i ∈ E :=
    IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)
  have em : E ≤ S.restrictScalars ℂ :=
    fun z hz => S.algebraMap_mem (⟨z,hz⟩ : E)
  obtain ⟨hk,hw,hu,_⟩ := coeff_coords h
  have el : E ≤ Coefficients h := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact hw
    · exact hu
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · have ht : (k h)⁻¹ ∈ S := IntermediateField.mem_adjoin_simple_self _ _
      have v := S.inv_mem ht
      rw [inv_inv] at v
      exact v
    · exact em (gen 0)
    · exact em (gen 1)
  · intro z hz
    obtain ⟨p,q,rfl⟩ := (IntermediateField.mem_adjoin_simple_iff E (α:=(k h)⁻¹) z).mp hz
    exact div_mem (eval_in el (inv_mem hk) p) (eval_in el (inv_mem hk) q)

theorem physical_W67
    (cin : ∀ x ∈ IntermediateField.adjoin ℂ (Set.range ![W h,U h]), x ∈ O)
    (small : Reduces O (k h)⁻¹ 0) : δ (W h) ∈ O := by
  let E := IntermediateField.adjoin ℂ (Set.range ![W h,U h])
  have gen (i : Fin 2) : ![W h,U h] i ∈ O :=
    cin _ (IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i))
  let a := algebraMap ℂ K (m.a:ℂ)
  let b := algebraMap ℂ K (m.b:ℂ)
  let l := algebraMap ℂ K (m.lam:ℂ)
  have ha : a ∈ O.toSubring := cin _ (E.algebraMap_mem _)
  have hb : b ∈ O.toSubring := cin _ (E.algebraMap_mem _)
  have hl : l ∈ O.toSubring := cin _ (E.algebraMap_mem _)
  have ik := Fast.as_member small
  have two : (2:K) ∈ O.toSubring := natCast_mem O.toSubring 2
  have eq : δ (W h) = a*l*((k h)⁻¹)^2 - a^2*((k h)⁻¹)^4 - 2*U h - W h^2 - a*b := by
    rw [inv_pow,inv_pow,← div_eq_mul_inv,← div_eq_mul_inv]
    exact eq_sub_of_add_eq (eq_sub_of_add_eq (shear_law h))
  rw [eq]
  exact O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem
    (O.toSubring.sub_mem (O.toSubring.mul_mem (O.toSubring.mul_mem ha hl) (O.pow_mem ik 2))
      (O.toSubring.mul_mem (O.pow_mem ha 2) (O.pow_mem ik 4)))
    (O.toSubring.mul_mem two (gen 1))) (O.pow_mem (gen 0) 2)) (O.toSubring.mul_mem ha hb)

theorem physical_rates67
    (cin : ∀ x ∈ IntermediateField.adjoin ℂ (Set.range ![W h,U h]), x ∈ O)
    (small : Reduces O (k h)⁻¹ 0) (hm : μ ∈ O) (hx : μ*X h ∈ O)
    (hu : μ*δ (U h) ∈ O) :
    (∀ x ∈ IntermediateField.adjoin ℂ (Set.range ![W h,U h]), μ*δ x ∈ O) ∧
    μ*δ ((k h)⁻¹)/(k h)⁻¹ ∈ O := by
  constructor
  · intro z hz
    refine IntermediateField.adjoin_induction ℂ (p:=fun x _ => μ*δ x ∈ O)
      ?_ ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact O.toSubring.mul_mem hm (physical_W67 h cin small)
      · exact hu
    · intro a
      rw [Derivation.map_algebraMap,mul_zero]
      exact O.zero_mem
    · intro x y _ _ dx dy
      rw [Derivation.map_add,mul_add]
      exact O.toSubring.add_mem dx dy
    · intro x ex dx
      exact scale_inv (A:=O.toSubring) (cin _ (inv_mem ex)) dx
    · intro x y ex ey dx dy
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      convert O.toSubring.add_mem (O.toSubring.mul_mem (cin _ ex) dy)
        (O.toSubring.mul_mem (cin _ ey) dx) using 1
      ring
  · have nz : k h ≠ 0 := inc_ne (curvature_nonzero h)
    have e : μ*δ ((k h)⁻¹)/(k h)⁻¹ = -(μ*X h) := by
      rw [Derivation.leibniz_inv,smul_eq_mul,X]
      field_simp
      ring
    rw [e]
    exact O.toSubring.neg_mem hx

end QSR.Integration.Ord.AxisField.Lower
