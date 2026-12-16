import Parts70
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

variable {w v x y d e f : ResidueField O}
variable (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (hx : Reduces O (η * X h) x) (hy : Reduces O (η * y68 h) y)
    (hd : Reduces O (η^2 * δ (X h)) d) (he : Reduces O (η^2 * δ (y68 h)) e)
    (hf : Reduces O (η^3 * δ (δ (X h))) f)

theorem read70 (rows : FieldRows h r) :
    read55 h r rem70 =
    -((k h)^4 * slow70 ((k h)⁻¹ * δ^[1] (k h)) ((k h)⁻¹ * δ^[2] (k h))
        (q68 h + W h^2 + δ (W h)) (δ (δ (W h))) (δ (δ (δ (W h)))) +
      (realInclusion m.a)^2 * fast70 ((k h)⁻¹ * δ^[1] (k h)) ((k h)⁻¹ * δ^[2] (k h))
        ((k h)⁻¹ * δ^[3] (k h))) := by
  have one : δ (W h) = algebraMap ℂ K (m.a:ℂ)*δ^[1] (j h) := (scaled_rates68 h 1).symm
  have two : δ (δ (W h)) = algebraMap ℂ K (m.a:ℂ)*δ^[2] (j h) := (scaled_rates68 h 2).symm
  have three : δ (δ (δ (W h))) = algebraMap ℂ K (m.a:ℂ)*δ^[3] (j h) := (scaled_rates68 h 3).symm
  rw [three,two,one,shear h]
  conv => rhs; rw [← zero_sub,← mul_zero ((2:K)*(realInclusion m.a)^3),← rowP_zero h r rows]
  rfl

theorem scaleP70 {F : Type} [Field F] (k a b p η l : F) (nz : k ≠ 0) :
    k⁻¹^4 * η^4 / l^2 * -(k^4*p+a^2*b) =
      -((η/l)^2 * (η^2*p) + (k⁻¹^2/l)^2 * a^2 * (η^4*b)) := by
  rw [mul_neg,mul_add,show k⁻¹^4 * η^4 / l^2 * (k^4*p) =
    (k⁻¹*k)^4*((η/l)^2*(η^2*p)) by ring,inv_mul_cancel₀ nz,one_pow,one_mul]
  ring

include co st g hw hu hx hy hd he hf in
theorem transfer70 (rows : FieldRows h r) {l : K} (nl : l ≠ 0)
    {t u : ResidueField O} (lt : Reduces O ((k h)⁻¹^2/l) t) (le : Reduces O (η/l) u) :
    u^2*v^2*(e-2*x*y+2*y^2) + t^2*(putConstant co (m.a:ℂ))^2*(x*f+d^2-2*x^2*d) = 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have sl := slots70 h r co st g (as_member hw) (as_member hu)
  have z := low70 h r co st g.tiny nl (as_member lt) (as_member le) sl 4 4 2 rem70 checkP70
  rw [read70 h r rows,scaleP70 (k h) _ _ _ _ _ (inc_ne (curvature_nonzero h))] at z
  obtain ⟨p,q⟩ := parts70 h co st g hw hu hx hy hd he hf
  have ra : Reduces O (realInclusion m.a) _ := co.specialize (m.a:ℂ)
  have eq := ((((le.pow 2).mul p).add (((lt.pow 2).mul (ra.pow 2)).mul q)).neg).unique z
  apply (mul_right_injective₀ (by norm_num : (-16:ResidueField O) ≠ 0))
  linear_combination eq

end QSR.Integration.Ord.AxisField.Lower
