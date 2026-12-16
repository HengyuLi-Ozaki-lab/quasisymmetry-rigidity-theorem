import Jets68
import ValueP68
import ValueH68
import ValueG68
import FaceCheckP68
import FaceCheckH68
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K}

theorem faces68 (rows : FieldRows h r)
    (co : ConstantsIn O) (small : Reduces O (k h)⁻¹ 0)
    (reg : ∀ z ∈ intrinsic h, δ z / z ∈ O)
    {w v x y dx dy ddx ddy : ResidueField O}
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (hx : Reduces O (X h) x) (hy : Reduces O (y68 h) y)
    (hdx : Reduces O (δ (X h)) dx) (hdy : Reduces O (δ (y68 h)) dy)
    (hddx : Reduces O (δ (δ (X h))) ddx) (hddy : Reduces O (δ (δ (y68 h))) ddy)
    (nv : v ≠ 0) (cg : checkFace68 6 5 24 originalG59 faceG68 = true) :
    let c := putConstant co (m.a:ℂ)*putConstant co (m.b:ℂ)
    A68 c w v x y dx dy ddy = 0 ∧ R68 c w v x y dx dy ddy = 0 ∧
      G68 c w v x y dx dy ddy = 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  intro c
  obtain ⟨k1,k2,k3,j1,j2,j3,j4⟩ :=
    regular_jets68 h co small reg hw hu hx hy hdx hdy hddx hddy
  have slots := slots68 h r co small (as_member hw) reg
  have m0 : ∀ i, Reduces O (read55 h r (source68 i)) (expanded68 c w v x y dx dy ddx ddy i) := by
    intro i
    cases i
    · exact (co.specialize (m.a:ℂ)).mul (co.specialize (m.b:ℂ))
    rename_i i
    cases i
    · rw [shear h] at hw; exact hw
    rename_i i
    cases i
    · exact k1
    rename_i i
    cases i
    · exact k2
    rename_i i
    cases i
    · exact k3
    rename_i i
    cases i
    · exact j1
    rename_i i
    cases i
    · exact j2
    rename_i i
    cases i
    · exact j3
    rename_i i
    exact j4
  have useRow := transfer68 h r co small slots m0
  have gz : read55 h r originalG59 = 0 := by
    change read55 h r g57 / (3*(realInclusion m.a)^2*(k h)^8) = 0
    rw [g57_vanish h r rows,zero_div]
  have a := useRow 4 3 2 originalP59 faceP68 (rowP_zero h r rows) rowP68
  have b := useRow 6 3 12 originalH59 faceH68 (hstar_read h r rows) rowH68
  have g := useRow 6 5 24 originalG59 faceG68 gz cg
  rw [valueP68] at a
  rw [valueH68] at b
  rw [valueG68] at g
  have rr := (mul_eq_zero.mp a).resolve_left (by exact mul_ne_zero (by norm_num) (pow_ne_zero 2 nv))
  rw [rr,mul_zero,zero_add] at b
  have q := (mul_eq_zero.mp b).resolve_left (by exact mul_ne_zero (by norm_num) (pow_ne_zero 2 nv))
  exact ⟨(mul_eq_zero.mp q).resolve_left (mul_ne_zero (by norm_num) nv),rr,
    (mul_eq_zero.mp g).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 nv))⟩

end QSR.Integration.Ord.AxisField.Lower
