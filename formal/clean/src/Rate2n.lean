import JointCases156
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 200000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
  {h : Ready u m} {O : ValuationSubring K} {η : K}
  {x y e p : ResidueField O}

theorem compare2n (co : ConstantsIn O) (g : Tangent69 h O η)
    (de : Reduces O (δ η) (-p)) (n : p+2≠0) (dp : Pair74 h O η 1 p (-p*(p+2)))
    (r : Pair74 h O η (η⁻¹*η⁻¹) (x/(8*(p+2))) y)
    (d : Pair74 h O η 1 x e) : y=(e-p*x)/(8*(p+2)) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have dv : Pair74 h O η 1 (8*(p+2)) (-p*(8*(p+2))) := by
    have f := (dp.add (num2g co 2)).num 8
    simp only [Nat.cast_ofNat] at f
    convert f using 1 <;> ring
  have a := dv.times (restore2m g de r)
  have ne : 8*(p+2)≠0 := mul_ne_zero (by norm_num) n
  have eq := mul_div_cancel₀ x ne
  rw [eq] at a
  have z := (subW1e a d).zero g (sub_self x)
  rw [eq_div_iff ne]
  linear_combination z - p*eq

end QSR.Integration.Ord.AxisField.Lower
