import Assembly79

/-! On the isotropic branch x²+s²=0, x/s is a constant square root of
−1. Comparing derivatives twice determines the surviving jet relations. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem null80 (h : Ready u m) {O : ValuationSubring K} {η : K}
    (co : ConstantsIn O) (g : Tangent69 h O η)
    {x s p d f z q t l : ResidueField O} (ns : s ≠ 0) (np : p ≠ 0)
    (u : Pair74 h O η 1 x (x*d)) (y : Pair74 h O η 1 s p)
    (du : Pair74 h O η 1 (x*d) (x*f+l*(x*d)))
    (dy : Pair74 h O η 1 p (q+l*p))
    (a0 : x^2+s^2=0) (e3 : -2*(-t-d*q+f*p+z*s)=0) (clock : q+l*p=0) :
    d ≠ 0 ∧ s*d=p ∧ s*f=q ∧ s*z=t ∧ f = -l*d := by
  letI : CharZero (ResidueField O) := co.characteristic
  have nx : x ≠ 0 := by
    intro hx
    rw [hx,zero_pow (by decide : 2 ≠ 0),zero_add] at a0
    exact pow_ne_zero 2 ns a0
  have hi : (x/s)^2 = -1 := by
    rw [div_pow,div_eq_iff (pow_ne_zero 2 ns)]
    linear_combination a0
  have root := rootPair79 (h:=h) (η:=η) co hi
  have ry := root.times y
  rw [div_mul_cancel₀ _ ns,mul_zero,add_zero] at ry
  have a := u.unique79 g ry
  have sd : s*d = p := by
    apply mul_left_cancel₀ (div_ne_zero nx ns)
    rw [← mul_assoc,div_mul_cancel₀ _ ns]
    exact a
  have rp := root.times dy
  rw [mul_zero,add_zero,← a,clock,mul_zero] at rp
  have b := du.unique79 g rp
  have fl : f = -l*d := by
    apply mul_left_cancel₀ nx
    linear_combination b
  have sf : s*f = q := by
    rw [fl]
    linear_combination -clock - l*sd
  refine ⟨fun h0 => np (by rw [← sd,h0,mul_zero]),sd,sf,?_,fl⟩
  linear_combination -e3 / 2 + f*sd - d*sf

end QSR.Integration.Ord.AxisField.Lower
