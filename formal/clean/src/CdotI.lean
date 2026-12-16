import CurveI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CubicI
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 200000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

variable {a b r z x y N : K} {A U C : ResidueField O}


noncomputable def cdotF (z r a b : K) : K := (((-3)*(r^3))+((-6)*(z*(r^4))))

theorem cdotF_read (rz : Reduces O z n) (rr : Reduces O r 0)
    (ra : Reduces O a 0) (rb : Reduces O b 0) :
    Reduces O (cdotF z r a b) (0) := by
  have t := ((((num O 3).neg).mul (rr.pow 3)).add (((num O 6).neg).mul (rz.mul (rr.pow 4))))
  norm_num only [mul_zero,zero_mul,zero_add,add_zero,neg_zero] at t
  unfold cdotF
  convert t using 1 <;> ring

noncomputable def cdotJ (z r a b : K) : K := 0

theorem cdotJ_read (rz : Reduces O z n) (rr : Reduces O r 0)
    (ra : Reduces O a 0) (rb : Reduces O b 0) :
    Reduces O (cdotJ z r a b) (0) := by
  have t := (num O 0)
  norm_num only [mul_zero,zero_mul,zero_add,add_zero,neg_zero] at t
  unfold cdotJ
  convert t using 1 <;> ring

noncomputable def cdotL (z r a b : K) : K := (((3*z)+((-144)*((r^3)*(z^2))))+(((-72)*(z*(r^2)))+((30*(r*z))+(36*((r^2)*(z^2))))))

theorem cdotL_read (rz : Reduces O z n) (rr : Reduces O r 0)
    (ra : Reduces O a 0) (rb : Reduces O b 0) :
    Reduces O (cdotL z r a b) (3*n) := by
  have t := ((((num O 3).mul rz).add (((num O 144).neg).mul ((rr.pow 3).mul (rz.pow 2)))).add ((((num O 72).neg).mul (rz.mul (rr.pow 2))).add (((num O 30).mul (rr.mul rz)).add ((num O 36).mul ((rr.pow 2).mul (rz.pow 2))))))
  norm_num only [mul_zero,zero_mul,zero_add,add_zero,neg_zero] at t
  unfold cdotL
  convert t using 1 <;> ring

theorem cdot_eq (z r a b : K) :
    cdot z r a=a*cdotF z r a b + b*cdotJ z r a b + r^3*cdotL z r a b := by
  unfold cdot cdotF cdotJ cdotL
  unfold gr px
  ring

theorem cdot_read (rz : Reduces O z n) (rr : Reduces O r 0)
    (ra : Reduces O a 0) (rb : Reduces O b 0)
    (sa : Reduces O (N*a) A) (sb : Reduces O (N*b) U) (sc : Reduces O (N*r^3) C) :
    Reduces O (N*cdot z r a) (3*C*n) := by
  rw [cdot_eq z r a b]
  convert prod sa sb sc (cdotF_read rz rr ra rb) (cdotJ_read rz rr ra rb)
    (cdotL_read rz rr ra rb) using 1
  ring
end QSR.Integration.Ord.AxisField.Lower.CubicI
