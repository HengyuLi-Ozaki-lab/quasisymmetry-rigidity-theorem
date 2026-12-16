import Low72
import Data72
import Jets70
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

noncomputable def value72 {F : Type} [Field F] (x y s z : F) :=
  ((25*x^2-y)*s^2 + 26*x*s*z) + 8*z^2

theorem scale72 {k x y a s z b : K} (nk : k ≠ 0) :
    k⁻¹^6 * b^2 * ((k^6 * s^2 * (a^5)⁻¹) * value72 x y s z) =
      s^2 * (a^5)⁻¹ * value72 (b*x) (b^2*y) s (b*z) := by
  rw [show k⁻¹^6 * b^2 * ((k^6 * s^2 * (a^5)⁻¹) * value72 x y s z) =
      (k⁻¹*k)^6 * (s^2 * (a^5)⁻¹ * (b^2 * value72 x y s z)) by ring,
      inv_mul_cancel₀ nk,one_pow,one_mul]
  unfold value72
  ring

theorem vanish72 (rows : FieldRows h r) : read55 h r combo72 = 0 := by
  have hg : read55 h r originalG59 = 0 := by
    change read55 h r g57 / (3*(realInclusion m.a)^2*(k h)^8) = 0
    rw [g57_vanish h r rows,zero_div]
  have hp : read55 h r originalP59 = 0 := rowP_zero h r rows
  have hh : read55 h r originalH59 = 0 := hstar_read h r rows
  change (read55 h r originalG59 + read55 h r principalC72 * read55 h r originalH59) -
    (read55 h r principalD72 * δ (read55 h r originalP59) +
      read55 h r principalY72 * read55 h r originalP59) = 0
  rw [hg,hp,hh,map_zero,mul_zero,mul_zero,mul_zero,zero_add,sub_zero]

include co st g hw hu hx hy hd he hf in
theorem transfer72 (rows : FieldRows h r) (sm : Reduces O ((k h)⁻¹^2/η) 0)
    (nv : v ≠ 0) (cc : check72 6 2 (runCode (.sub combo72 target72)) = true) :
    d = 4*x^2-6*x*y+8*y^2 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have z := low72 h r co st g.tiny g.ne sm (slots70 h r co st g (as_member hw) (as_member hu))
    6 2 _ cc
  change Reduces O ((k h)⁻¹^6 * η^2 * (read55 h r combo72 - read55 h r target72)) 0 at z
  rw [vanish72 h r rows,zero_sub,mul_neg] at z
  have one : δ (W h) = algebraMap ℂ K (m.a:ℂ)*δ^[1] (j h) := (scaled_rates68 h 1).symm
  have two : δ (δ (W h)) = algebraMap ℂ K (m.a:ℂ)*δ^[2] (j h) := (scaled_rates68 h 2).symm
  let s := q68 h + W h^2 + δ (W h)
  let i := (k h)⁻¹ * δ^[1] (k h)
  let j := (k h)⁻¹ * δ^[2] (k h)
  let a := realInclusion m.a
  have read : read55 h r target72 = ((k h)^6 * s^2 * (a^5)⁻¹) *
      value72 i j s (δ (δ (W h))) := by
    unfold s
    rw [two,one,shear h]
    rfl
  rw [read,scale72 (show k h ≠ 0 from inc_ne (curvature_nonzero h))] at z
  obtain ⟨rx,ry,_⟩ := k70 h co hx hd hf
  obtain ⟨rs,rz,_⟩ := w70 h co st g hw hu hx hy hd he
  have a25 : Reduces O 25 25 := by simpa only [map_ofNat] using co.specialize (25:ℂ)
  have a26 : Reduces O 26 26 := by simpa only [map_ofNat] using co.specialize (26:ℂ)
  have a8 : Reduces O 8 8 := by simpa only [map_ofNat] using co.specialize (8:ℂ)
  have ra : Reduces O a _ := co.specialize (m.a:ℂ)
  have na := (map_ne_zero (putConstant co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have rr := ((((a25.mul (rx.pow 2)).sub ry).mul (rs.pow 2)).add
    (((a26.mul rx).mul rs).mul rz)).add (a8.mul (rz.pow 2))
  have q := ((((rs.pow 2).mul ((ra.pow 5).inv (pow_ne_zero _ na))).mul rr).neg).unique z
  have val := (mul_eq_zero.mp (neg_eq_zero.mp q)).resolve_left
    (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (by norm_num) nv)) (inv_ne_zero (pow_ne_zero 5 na)))
  apply mul_right_injective₀ (show (4:ResidueField O)*v^2 ≠ 0 by exact mul_ne_zero (by norm_num) (pow_ne_zero _ nv))
  linear_combination -val

end QSR.Integration.Ord.AxisField.Lower
