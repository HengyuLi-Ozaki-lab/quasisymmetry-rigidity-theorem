import Check94
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 10500000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

theorem xd94 {b d : ResidueField O} (nx : X h ≠ 0) (nb : b ≠ 0)
    (sx : Reduces O (η * X h) 0)
    (hb : Reduces O ((X h)⁻¹ / (k h)⁻¹^2) b)
    (hd : Reduces O ((X h)⁻¹*η*((k h)⁻¹*δ^[2] (k h))) d) :
    Reduces O ((k h)⁻¹^2*η*δ (X h)) (d/b) := by
  have e : δ (X h) = (k h)⁻¹*δ^[2] (k h) - X h ^ 2 := by
    rw [X,div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv]
    change _ = (k h)⁻¹ * δ (δ (k h)) - _
    simp only [smul_eq_mul,div_eq_mul_inv]
    ring
  have z := hb.inv nb
  rw [inv_div,div_inv_eq_mul] at z
  have q := z.mul (hd.sub sx)
  rw [sub_zero,mul_assoc _ (X h),mul_sub,← mul_assoc (X h),← mul_assoc (X h),
    mul_inv_cancel₀ nx,one_mul] at q
  rw [show b⁻¹*d=d/b by rw [div_eq_inv_mul]] at q
  convert q using 1
  rw [e]
  ring

theorem force94 (rows : FieldRows h r) {w v b d : ResidueField O}
    (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nx : X h ≠ 0) (hb : Reduces O ((X h)⁻¹/(k h)⁻¹^2) b) (nb : b ≠ 0)
    (sm : Reduces O (η / (k h)⁻¹^2) 0) (sx : Reduces O (η * X h) 0)
    (hd : Reduces O ((X h)⁻¹*η*((k h)⁻¹*δ^[2] (k h))) d) :
    let D := read55 h r (dot81 r81 r81)
    Reduces O ((k h)⁻¹ ^ 4 * η * (2*δ (δ D) - 4*X h*δ D + 5*W h*δ D))
      (-(4*putConstant co (m.a:ℂ)^2*(d/b))) := by
  intro D
  have slots := slots81 h r co st g hw hu nx hb nb
  have q := low81 h r co st sm slots 4 1 rem94 support94
  have p : read55 h r P81 = 0 := by
    change (realInclusion m.a)^3*read55 h r originalP59 = 0
    have z : read55 h r originalP59 = 0 := rowP_zero h r rows
    rw [z,mul_zero]
  obtain ⟨_,hx,hW,_⟩ := readS74 h r
  change Reduces O ((k h)⁻¹^4*η^1*(2*read55 h r P81-
    (2*δ (δ D) - 4*read55 h r X74*δ D + 5*read55 h r W74*δ D) -
    4*(realInclusion m.a)^2*(k h)^2*δ (read55 h r X74))) 0 at q
  rw [p,hx,hW,pow_one,mul_zero,zero_sub] at q
  have a : Reduces O (4*(realInclusion m.a)^2) (4*putConstant co (m.a:ℂ)^2) := by
    have t := co.specialize (4*(m.a:ℂ)^2)
    rw [map_mul,map_ofNat,map_pow,map_mul,map_ofNat,map_pow] at t
    exact t
  have sum := (q.add (a.mul (xd94 h nx nb sx hb hd))).neg
  rw [zero_add] at sum
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have id : (k h)⁻¹^4*(k h)^2 = (k h)⁻¹^2 := by
    rw [show (4:ℕ)=2+2 from rfl,pow_add,mul_assoc,← mul_pow,inv_mul_cancel₀ nk,one_pow,mul_one]
  convert sum using 1
  linear_combination -4*(realInclusion m.a)^2*η*δ (X h)*id

end QSR.Integration.Ord.AxisField.Lower
