import AssemblyW1d
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 350000000
set_option maxRecDepth 96000

variable {Ω : Set V} {B₀ u₀ : Target.Field} {Ψ : Scalar} {mark : Mark Ω B₀ Ψ}
    {h : Ready u₀ mark} {O : ValuationSubring K} {η : K}

/-- Convert a fixed differential constant in the physical fraction field to a real scalar. -/
theorem realConstantW1e {x : K} (dx : δ x = 0) (rx : conjugateK x = x) :
    ∃ a : ℝ, x = realInclusion a := by
  obtain ⟨c,hc⟩ := (constant_iff x).mp dx
  rw [hc,conjugateK_constant] at rx
  obtain ⟨a,ha⟩ := Complex.conj_eq_iff_real.mp ((algebraMap ℂ K).injective rx)
  exact ⟨a,by rw [hc,ha];rfl⟩

theorem circleEquationW1e {x y U C : K} (nx : x ≠ 0) (nu : U ≠ 0) (nc : C ≠ 0)
    (eq : U^2*(C^2+4*C+2)=8) :
    (y-(y+4/(x^2*C*U)))^2+(x⁻¹^2-(x^2*C/(C+2))⁻¹)^2 =
      2*((x^2*C/(C+2))⁻¹)^2 := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have n := mul_ne_zero (pow_ne_zero 2 nx) nc
  have c : x⁻¹^2-(x^2*C/(C+2))⁻¹ = -2/(x^2*C) := by
    rw [inv_div,inv_pow,inv_eq_one_div]
    field_simp
  rw [c,inv_div,show y-(y+4/(x^2*C*U)) = -(4/(x^2*C*U)) by ring,neg_sq]
  rw [div_pow,div_pow,div_pow,mul_pow (x^2*C) U]
  apply mul_left_cancel₀ (pow_ne_zero 2 n)
  rw [mul_add,mul_comm ((x^2*C)^2) (U^2),div_mul_eq_div_div,
    mul_div_cancel₀ _ (pow_ne_zero 2 n),mul_div_cancel₀ _ (pow_ne_zero 2 n),
    mul_left_comm _ (2:K),mul_div_cancel₀ _ (pow_ne_zero 2 n)]
  field_simp
  linear_combination -2*eq

theorem circleW1e (h : Ready u₀ mark) {U C : K}
    (dk : δ (k h) ≠ 0) (nu : U ≠ 0) (nc : C ≠ 0) (np : C+2 ≠ 0)
    (ru : conjugateK U = U) (rc : conjugateK C = C)
    (dj : k h^3*(δ (j h)/δ (k h))=U)
    (eq : U^2*(C^2+4*C+2)=8)
    (du : k h*(δ (k h))⁻¹ * δ U = U*C*(1+U^2/4))
    (dc : k h*(δ (k h))⁻¹ * δ C= -C*(C+2)) :
    ∃ α β : ℝ, α ≠ 0 ∧
      (j h-realInclusion β)^2+((k h)⁻¹^2-(realInclusion α)⁻¹)^2=2*((realInclusion α)⁻¹)^2 := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let η := k h*(δ (k h))⁻¹
  let P := k h^2*C
  let V := P*U
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have nt : η ≠ 0 := mul_ne_zero nk (inv_ne_zero dk)
  have nP : P ≠ 0 := mul_ne_zero (pow_ne_zero 2 nk) nc
  have nV : V ≠ 0 := mul_ne_zero nP nu
  have kreal : conjugateK (k h) = k h := conjugateK_real (g:=Pivot.k mark) (fun _ => rfl)
  have jreal : conjugateK (j h) = j h := conjugateK_real (g:=S mark) (fun _ => rfl)
  have preal : conjugateK P = P := by dsimp only [P];rw [map_mul,map_pow,kreal,rc]
  have vreal : conjugateK V = V := by dsimp only [V];rw [map_mul,preal,ru]
  have power : η*δ (k h^2) = 2*k h^2 := by
    rw [Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,show 2-1=1 by decide]
    dsimp only [η]
    linear_combination 2*k h^2*(inv_mul_cancel₀ dk)
  have ps : η*δ P = -P*C := by
    dsimp only [P]
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    change η*δ C = _ at dc
    linear_combination k h^2*dc+C*power
  have vs : η*δ V = V*C*U^2/4 := by
    dsimp only [V]
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    change η*δ U = _ at du
    linear_combination P*du+U*ps
  have js : k h^2*(η*δ (j h))=U := by
    rw [←dj,div_eq_mul_inv]
    dsimp only [η]
    ring
  have da : δ (P/(C+2)) = 0 := by
    apply mul_left_cancel₀ nt
    rw [mul_zero,deriv_div δ _ _ np,map_add,derivative_numeral δ 2,add_zero,
      ←mul_div_assoc]
    change η*δ C = _ at dc
    have e : η*(δ P*(C+2)-P*δ C)=0 := by
      linear_combination (C+2)*ps-P*dc
    rw [e,zero_div]
  have db : δ (j h+4/V) = 0 := by
    apply mul_left_cancel₀ nt
    rw [mul_zero,map_add,deriv_div δ _ _ nV,derivative_numeral δ 4,zero_mul,mul_add,
      ←mul_div_assoc]
    have e : η*(0-4*δ V) = -(η*δ (j h))*V^2 := by
      have a : V*(η*δ (j h)) = C*U^2 := by
        dsimp only [V,P]
        linear_combination C*U*js
      linear_combination -4*vs+V*a
    rw [e,mul_div_cancel_right₀ _ (pow_ne_zero 2 nV),add_neg_cancel]
  obtain ⟨α,ha⟩ := realConstantW1e da (by rw [map_div₀,preal,map_add,rc,map_ofNat])
  obtain ⟨β,hb⟩ := realConstantW1e db (by rw [map_add,jreal,map_div₀,map_ofNat,vreal])
  refine ⟨α,β,?_,?_⟩
  · intro hz
    rw [hz,map_zero] at ha
    exact div_ne_zero nP np ha
  rw [←ha,←hb]
  exact circleEquationW1e (y:=j h) nk nu nc eq

end QSR.Integration.Ord.AxisField.Lower

