import LowerWord50

/-! The actual coefficient field and its ordinary arclength differentiation
under the algebraic alternative of the measured dimension-three test. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m)

noncomputable def Coefficients := IntermediateField.adjoin ℂ (Set.range ![k h,W h,U h])

theorem coeff_coords : k h ∈ Coefficients h ∧ W h ∈ Coefficients h ∧
    U h ∈ Coefficients h ∧ δ (j h) ∈ Coefficients h ∧ δ (W h) ∈ Coefficients h := by
  have m0 (i : Fin 3) : ![k h,W h,U h] i ∈ Coefficients h :=
    IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)
  have dj := (shear_first h (show k h ∈ Coefficients h from m0 0) (m0 1)).2.mp (m0 2)
  refine ⟨m0 0,m0 1,m0 2,dj,?_⟩
  rw [shear,Derivation.leibniz,Derivation.map_algebraMap,smul_eq_mul,smul_eq_mul,mul_zero,add_zero]
  exact mul_mem ((Coefficients h).algebraMap_mem _) dj

theorem coeff_linear (caseV : VelocityThree h) {v : K}
    (dk : LinearSpeed (Coefficients h) v (δ (k h))) :
    ∀ z ∈ Coefficients h, LinearSpeed (Coefficients h) v (δ z) := by
  obtain ⟨hk,hw,hu,_,dw⟩ := coeff_coords h
  have le : Positions h ≤ Coefficients h := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact hk
    · exact hw
  have hd : ∀ z ∈ Positions h, LinearSpeed (Coefficients h) v (δ z) := by
    intro z hz
    refine linear_span (d:=δ) le ?_ hz
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact dk
    · exact .base dw
  have du := algebraic_linear le hu hd caseV.1
  intro z hz
  refine linear_span (d:=δ) (T:=Set.range ![k h,W h,U h]) le_rfl ?_ hz
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact dk
  · exact .base dw
  · exact du

theorem velocity_bounds (caseV : VelocityThree h) :
    let E := Coefficients h
    (∀ z ∈ E, LinearSpeed E (X h) (δ z)) ∧
    LinearSpeed E (X h) (δ (δ (j h))) ∧
    ∃ a b c l : K, a ∈ E ∧ b ∈ E ∧ c ∈ E ∧ l ∈ E ∧
      δ (δ (δ (j h))) = a + b*X h + c*X h^2 + l*δ (X h) := by
  intro E
  obtain ⟨hk,_,_,dj,_⟩ := coeff_coords h
  have nz : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have dk : k h * X h = δ (k h) := mul_div_cancel₀ _ nz
  have dx := coeff_linear h caseV (v:=X h)
    (dk ▸ LinearSpeed.left hk (.speed E (X h)))
  have second := dx _ dj
  exact ⟨dx,second,second.derivative dx⟩

noncomputable def normJet (e : K) (n : ℕ) (x : K) :=
  ((X h)⁻¹)^n * e^(n-1) * δ^[n] x

theorem shear_zero (caseV : VelocityThree h) {O : ValuationSubring K}
    (base : ∀ z ∈ Coefficients h, z ∈ O) (small : Reduces O (X h)⁻¹ 0)
    (e : O) (n : ℕ) (jets : ∀ i : ℕ, 0 < i → i ≤ n → normJet h e i (k h) ∈ O) :
    Reduces O (normJet h e (n+1) (j h)) 0 :=
  lower_symbol (coeff_linear h caseV (.speed _ _)) (coeff_coords h).2.2.2.1
    base small e.property jets

theorem shear_second (caseV : VelocityThree h) {O : ValuationSubring K}
    (base : ∀ z ∈ Coefficients h, z ∈ O) (out : X h ∉ O) :
    Reduces O (δ (δ (j h)) / X h^2) 0 := by
  have nz : X h ≠ 0 := by rintro h0;exact out (h0.symm ▸ O.zero_mem)
  obtain ⟨w,hw,_,zero⟩ := pole_inverse out
  have small : Reduces O (X h)⁻¹ 0 := ⟨w,eq_inv_of_mul_eq_one_left hw,zero⟩
  have b := (velocity_bounds h caseV).2.1
  obtain ⟨a,c,ha,hc,eq⟩ := b
  have yy := ((Reduces.self (⟨a,base _ ha⟩ : O)).mul (small.pow 2)).add
    ((Reduces.self (⟨c,base _ hc⟩ : O)).mul small)
  have id : δ (δ (j h)) / X h^2 = a*((X h)⁻¹)^2 + c*(X h)⁻¹ := by
    rw [eq]
    field_simp [nz]
    ring
  rw [id]
  simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using yy

end QSR.Integration.Ord.AxisField.Lower
