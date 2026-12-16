import JointCases145
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {F : Type} [Field F] [CharZero F]
def PosIW1i (r : F) : Prop := ∃ a : ℚ, 0<a ∧ r=(a:F)
theorem posIW1i {x : F} (hx : ∃ n m : ℕ, n ≠ 0 ∧ m ≠ 0 ∧ (n:F) * x = -m) :
    PosIW1i (-x) := by
  obtain ⟨n,m,hn,hm,eq⟩ := hx
  refine ⟨(m:ℚ)/n,by positivity,?_⟩
  push_cast
  apply (eq_div_iff (Nat.cast_ne_zero.mpr hn)).mpr
  linear_combination -eq

theorem nonzeroIW1i {r : F} (pr : PosIW1i r) : r≠0 := by
  obtain ⟨x,hx,rfl⟩ := pr
  exact Rat.cast_ne_zero.mpr hx.ne'

theorem dominantW1i {r y : F} (pr : PosIW1i r) (py : PosIW1i (y-1)) :
    y*(2*y+r-2) ≠ 0 := by
  obtain ⟨a,ha,rfl⟩ := pr
  obtain ⟨b,hb,h⟩ := py
  rw [sub_eq_iff_eq_add.mp h]
  have v : (b+1)*(2*b+a) ≠ 0 := by positivity
  have nz : (((b+1)*(2*b+a):ℚ):F)≠0 := Rat.cast_ne_zero.mpr v
  push_cast at nz
  convert nz using 1
  ring

theorem polarIW1i {r : F} (pr : PosIW1i (r-1)) : 3*r-2≠0 := by
  obtain ⟨a,ha,h⟩ := pr
  rw [sub_eq_iff_eq_add.mp h]
  have v : 3*a+1≠0 := by positivity
  have nz : ((3*a+1:ℚ):F)≠0 := Rat.cast_ne_zero.mpr v
  push_cast at nz
  convert nz using 1
  ring

end QSR.Integration.Ord.AxisField.Lower
