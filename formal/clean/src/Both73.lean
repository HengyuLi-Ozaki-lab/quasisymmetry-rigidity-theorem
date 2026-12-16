import Face73
import Roots73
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
theorem both73 (rows : FieldRows h r)
    (sm : Reduces O ((k h)⁻¹^2/η) 0) {l : K} {α β : ResidueField O}
    (sa : Reduces O (η^3/l) α) (sb : Reduces O ((k h)⁻¹^4/l) β)
    (nz : x ≠ 0 ∨ y ≠ 0) (nv : v ≠ 0) : β = 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  let a := putConstant co (m.a:ℂ)
  let s := -2*v
  have ns : s ≠ 0 := mul_ne_zero (by norm_num) nv
  have na : a ≠ 0 := (map_ne_zero (putConstant co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have z : α*(13*s^3*w*y)+β*(8*a^2*s*F73 x y) = 0 :=
    face73 h r co st g hw hu hx hy hd he rows sm sa sb
  obtain ⟨rx,ry⟩ := xy73 h hx hy hd he
  have rs : Rate73 h O η 0 s (s*(y-2*x)) := sRate73 h co hu hx hy hd he
  have mw : δ (W h) ∈ O := by
    obtain ⟨u,_,_⟩ := w70 h co st g hw hu hx hy hd he
    have q : q68 h ∈ O := O.toSubring.mul_mem (co _) (co _)
    have e := O.toSubring.sub_mem (as_member u) (O.toSubring.add_mem q (O.pow_mem (as_member hw) 2))
    rwa [add_sub_cancel_left] at e
  have rw₀ := wRate73 h hw g mw
  have ra : Rate73 h O η 0 a 0 :=
    ⟨_,(intrinsic h).algebraMap_mem (m.a:ℂ),by rw [pow_zero,one_mul];exact co.specialize _,
      by rw [Derivation.map_algebraMap,mul_zero];exact Reduces.zero O⟩
  have p : Rate73 h O η 1 (13*s^3*w*y) ((y-4*x)*(13*s^3*w*y)) := by
    convert (((rs.cube.mulN 13).mul rw₀).mul ry) using 1; ring
  have q : Rate73 h O η 4 (8*a^2*s*F73 x y) (8*a^2*s*(y*F73 x y+4*Q73 x y)) := by
    convert (((ra.sq.mulN 8).mul rs).mul (frate73 h rx ry)) using 1; ring
  have d := carry73 h co g hx sa sb p q z
  have nq := noQ73 h co g hx hy hd he nz
  have eq : β * (32*a^2*s*Q73 x y) = 0 := by linear_combination d - y*z
  exact (mul_eq_zero.mp eq).resolve_right
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 na)) ns) nq)

end QSR.Integration.Ord.AxisField.Lower
