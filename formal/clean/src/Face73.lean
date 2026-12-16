import Parts73
import Low73
import Check73
import Carry73
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

variable {w v x y : ResidueField O}
variable (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (hx : Reduces O (η * X h) x) (hy : Reduces O (η * y68 h) y)
    (hd : Reduces O (η^2 * δ (X h)) (4*x^2-6*x*y+8*y^2))
    (he : Reduces O (η^2 * δ (y68 h)) (2*x*y-2*y^2))

include co st g hw hu hx hy hd he in
theorem face73 (rows : FieldRows h r)
    (sm : Reduces O ((k h)⁻¹^2/η) 0) {l : K} {α β : ResidueField O}
    (sa : Reduces O (η^3/l) α) (sb : Reduces O ((k h)⁻¹^4/l) β) :
    let s := -2*v
    let a := putConstant co (m.a:ℂ)
    α*(13*s^3*w*y) + β*(8*a^2*s*F73 x y) = 0 := by
  have slots := slots70 h r co st g (as_member hw) (as_member hu)
  have lo := low73 h r co st g.tiny g.ne sm (as_member sa) (as_member sb) slots _ identity73
  have zh : read55 h r H73 = 0 := by
    have hp : read55 h r originalP59 = 0 := rowP_zero h r rows
    have hh : read55 h r originalH59 = 0 := hstar_read h r rows
    let a := realInclusion m.a
    let b := realInclusion m.b
    let c := 11*(a*b+(a*j h)^2)+6*(a*δ^[1] (j h))
    change -(4*a^3) * (read55 h r originalH59 +
      (k h^2*c/6)*read55 h r originalP59) = 0
    rw [hp,hh,mul_zero,zero_add,mul_zero]
  let A := read55 h r partA73
  let B₀ := read55 h r partB73
  change Reduces O ((k h)⁻¹^6 * η^4/l *
    (read55 h r H73 - (k h^6*A+k h^2*B₀))) 0 at lo
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  rw [zh,zero_sub,mul_neg,show (k h)⁻¹^6 * η^4/l * (k h^6*A+k h^2*B₀) =
    ((k h)⁻¹*k h)^2 * ((k h)⁻¹^4 * η^4/l * (k h^4*A+B₀)) by ring,
    inv_mul_cancel₀ nk,one_pow,one_mul] at lo
  obtain ⟨a,b⟩ := parts73 h r co st g hw hu hx hy hd he
  exact neg_eq_zero.mp ((pair73 h nk sa sb a b).neg.unique lo)

end QSR.Integration.Ord.AxisField.Lower
