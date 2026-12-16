import Final2q
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem invlaw2q (h : Ready u m) :
    let ν := (k h^2)⁻¹
    let X := X h
    δ ν = -2*X*ν ∧ δ (δ ν) = (4*X^2-2*δ X)*ν ∧
    δ (δ (δ ν)) = (-8*X^3+12*X*δ X-2*δ (δ X))*ν := by
  intro ν f
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have e : δ ν = ν*(-2*f) := by
    unfold ν f X
    rw [Derivation.leibniz_inv,pow_two (k h),Derivation.leibniz]
    simp only [smul_eq_mul]
    field_simp
    <;> ring
  obtain ⟨v,q⟩ := product_rates68 e
  have two : δ 2 = 0 := Fast.derivative_numeral δ 2
  have dk (a : K) : δ (-2*a)= -2*δ a := by
    rw [Derivation.leibniz,map_neg,two,smul_eq_mul,smul_eq_mul,neg_zero,mul_zero,add_zero]
  rw [dk] at v
  rw [dk,dk] at q
  rw [q,v,e]
  constructor
  · ring
  constructor <;> ring

theorem wlaw2q (h : Ready u m) :
    let ν := (k h^2)⁻¹
    let J := y2g h
    let w := W h
    δ w = J*ν-w^2-q68 h ∧
    δ (δ w) = δ J*ν + J*δ ν - 2*w*δ w ∧
    δ (δ (δ w)) = δ (δ J)*ν + 2*δ J*δ ν + J*δ (δ ν) - 2*(δ w)^2 - 2*w*δ (δ w) := by
  intro ν J w
  have e : δ w = J*ν-w^2-q68 h := by
    unfold J y2g S74 ν w
    rw [mul_right_comm, mul_inv_cancel₀ (pow_ne_zero 2 (show k h ≠ 0 from inc_ne (curvature_nonzero h))),one_mul]
    ring
  have dq : δ (q68 h) = 0 := by
    simp only [q68,Derivation.leibniz,Derivation.map_algebraMap,smul_zero,zero_add]
  have v := congrArg δ e
  simp only [map_sub,pow_two,Derivation.leibniz,smul_eq_mul,dq] at v
  have e₁ : δ (δ w) = δ J*ν + J*δ ν - 2*w*δ w := by linear_combination v
  have q := congrArg δ e₁
  have two : δ 2 = 0 := Fast.derivative_numeral δ 2
  simp only [map_sub,map_add,Derivation.leibniz,smul_eq_mul,two] at q
  exact ⟨e,e₁,by linear_combination q⟩

theorem tlaw2q (h : Ready u m) :
    let a := realInclusion m.a
    let l := realInclusion m.lam
    let ν := (k h^2)⁻¹
    let J := y2g h
    let τ := inc (torsion h)
    2*a*τ = a*l-a^2*ν-J ∧
    2*a*δ τ = -a^2*δ ν-δ J ∧
    2*a*δ (δ τ) = -a^2*δ (δ ν)-δ (δ J) ∧
    2*a*δ (δ (δ τ)) = -a^2*δ (δ (δ ν))-δ (δ (δ J)) := by
  intro a l ν J τ
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have z : δ (W h)+q68 h+W h^2 = a*l/k h^2 - a^2/k h^4 - 2*(a*τ/k h^2) := shear_law h
  have e : 2*a*τ = a*l-a^2*ν-J := by
    unfold ν J y2g S74
    field_simp at z ⊢
    apply mul_left_cancel₀ (pow_ne_zero 4 nk)
    linear_combination z
  have da : δ a=0 := Derivation.map_algebraMap _ _
  have dl : δ l=0 := Derivation.map_algebraMap _ _
  have two : δ 2 = 0 := Fast.derivative_numeral δ 2
  have e₁ : 2*a*δ τ = -a^2*δ ν-δ J := by
    have q := congrArg δ e
    simp only [map_sub,pow_two,Derivation.leibniz,smul_eq_mul,two,da,dl] at q
    linear_combination q
  have next (x y z : K) (q : 2*a*x = -a^2*y-z) :
      2*a*δ x = -a^2*δ y-δ z := by
    have t := congrArg δ q
    simp only [map_sub,map_neg,pow_two,Derivation.leibniz,smul_eq_mul,two,da] at t
    linear_combination t
  have e₂ := next _ _ _ e₁
  exact ⟨e,e₁,e₂,next _ _ _ e₂⟩

end QSR.Integration.Ord.AxisField.Lower
