import Assembly48

/-! Measured curvature, scaled shear and scaled torsion in the first layer. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m)

noncomputable def W := inc (scaled h)
noncomputable def U := algebraMap ℂ K (m.a:ℂ) * inc (torsion h) / k h ^ 2
noncomputable def X := δ (k h) / k h

theorem shear (h : Ready u m) : W h = algebraMap ℂ K (m.a:ℂ) * j h := by
  rw [W,scaled_eq,map_mul,inc.commutes]
  rfl

theorem shear_law :
    let a := algebraMap ℂ K (m.a:ℂ)
    let b := algebraMap ℂ K (m.b:ℂ)
    let l := algebraMap ℂ K (m.lam:ℂ)
    δ (W h) + a*b + W h^2 = a*l/k h^2 - a^2/k h^4 - 2*U h := by
  intro a b l
  have t := congrArg inc (torsion_relation h)
  simp only [map_sub,map_add,map_mul,map_pow,inc.commutes,map_ofNat,← δ_inc] at t
  change 2*a*k h^2*inc (torsion h) =
      a*l*k h^2-a^2-k h^4*(δ (W h)+a*b+W h^2) at t
  have nz : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have cu : U h = a*inc (torsion h)/k h^2 := rfl
  rw [cu]
  field_simp [nz]
  linear_combination (k h)^4 * t

theorem shear_first {E : IntermediateField ℂ K} (hk : k h ∈ E) (hw : W h ∈ E) :
    j h ∈ E ∧ (U h ∈ E ↔ δ (j h) ∈ E) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let a := algebraMap ℂ K (m.a:ℂ)
  let b := algebraMap ℂ K (m.b:ℂ)
  let l := algebraMap ℂ K (m.lam:ℂ)
  have ha : a ∈ E := E.algebraMap_mem _
  have hb : b ∈ E := E.algebraMap_mem _
  have hl : l ∈ E := E.algebraMap_mem _
  have ne : a ≠ 0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have hj : j h ∈ E := by
    rw [← mul_div_cancel_left₀ (j h) ne]
    exact div_mem ((shear h) ▸ hw) ha
  have rate : δ (W h) = a*δ (j h) := by
    rw [shear,Derivation.leibniz,Derivation.map_algebraMap,smul_eq_mul,smul_eq_mul,mul_zero,add_zero]
  let z := a*l/k h^2 - a^2/k h^4 - a*b - W h^2
  have hz : z ∈ E := sub_mem (sub_mem (sub_mem (div_mem (mul_mem ha hl) (pow_mem hk 2))
    (div_mem (pow_mem ha 2) (pow_mem hk 4))) (mul_mem ha hb)) (pow_mem hw 2)
  have e : a * δ (j h) + 2*U h = z := by
    rw [← rate]
    unfold z
    linear_combination shear_law h
  have two : (2:K) ∈ E := by simpa using E.natCast_mem 2
  refine ⟨hj,?_,?_⟩
  · intro hU
    rw [← mul_div_cancel_left₀ (δ (j h)) ne,eq_sub_of_add_eq e]
    exact div_mem (sub_mem hz (mul_mem two hU)) ha
  · intro hd
    rw [← mul_div_cancel_left₀ (U h) (two_ne_zero : (2:K) ≠ 0),
      eq_sub_of_add_eq (by rw [add_comm];exact e : 2*U h+a*δ (j h)=z)]
    exact div_mem (sub_mem hz (mul_mem ha hd)) two

theorem first_coords : k h ∈ L h 1 ∧ W h ∈ L h 1 ∧ U h ∈ L h 1 ∧ X h ∈ L h 1 := by
  have a := pair_mem δ (k h) (j h) (show 0 ≤ 1 by decide)
  have b := pair_mem δ (k h) (j h) (le_refl 1)
  have w : W h ∈ L h 1 := by
    rw [shear]
    exact mul_mem ((L h 1).algebraMap_mem _) a.2
  exact ⟨a.1,w,(shear_first h a.1 w).2.mpr b.2,div_mem b.1 a.1⟩

theorem recover_first {E : IntermediateField ℂ K} (hk : k h ∈ E) (hw : W h ∈ E)
    (hu : U h ∈ E) (hx : X h ∈ E) : L h 1 ≤ E := by
  have nz : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have d : δ (k h) ∈ E := by
    rw [← div_mul_cancel₀ (δ (k h)) nz]
    exact mul_mem hx hk
  have j0 := shear_first h hk hw
  apply layer_le
  intro i hi
  interval_cases i
  · exact ⟨hk,j0.1⟩
  · exact ⟨d,j0.2.mp hu⟩

end QSR.Integration.Ord.AxisField.Lower
