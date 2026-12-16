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


noncomputable def adotF (z r a b : K) : K := ((((-6)*(r*z))+((-6)*((r^2)*(z^2))))+((48*(z*(r^2)))+(72*((r^3)*(z^2)))))

theorem adotF_read (rz : Reduces O z n) (rr : Reduces O r 0)
    (ra : Reduces O a 0) (rb : Reduces O b 0) :
    Reduces O (adotF z r a b) (0) := by
  have t := (((((num O 6).neg).mul (rr.mul rz)).add (((num O 6).neg).mul ((rr.pow 2).mul (rz.pow 2)))).add (((num O 48).mul (rz.mul (rr.pow 2))).add ((num O 72).mul ((rr.pow 3).mul (rz.pow 2)))))
  norm_num only [mul_zero,zero_mul,zero_add,add_zero,neg_zero] at t
  unfold adotF
  convert t using 1 <;> ring

noncomputable def adotJ (z r a b : K) : K := 1

theorem adotJ_read (rz : Reduces O z n) (rr : Reduces O r 0)
    (ra : Reduces O a 0) (rb : Reduces O b 0) :
    Reduces O (adotJ z r a b) (1) := by
  have t := (num O 1)
  norm_num only [mul_zero,zero_mul,zero_add,add_zero,neg_zero] at t
  unfold adotJ
  convert t using 1 <;> ring

noncomputable def adotL (z r a b : K) : K := ((((-576)*(z^2))+(36*(z^3)))+(((-576)*(r*(z^3)))+((1152*(r*(z^2)))+(1728*((r^2)*(z^3))))))

theorem adotL_read (rz : Reduces O z n) (rr : Reduces O r 0)
    (ra : Reduces O a 0) (rb : Reduces O b 0) :
    Reduces O (adotL z r a b) (36*n^3 - 576*n^2) := by
  have t := (((((num O 576).neg).mul (rz.pow 2)).add ((num O 36).mul (rz.pow 3))).add ((((num O 576).neg).mul (rr.mul (rz.pow 3))).add (((num O 1152).mul (rr.mul (rz.pow 2))).add ((num O 1728).mul ((rr.pow 2).mul (rz.pow 3))))))
  norm_num only [mul_zero,zero_mul,zero_add,add_zero,neg_zero] at t
  unfold adotL
  convert t using 1 <;> ring

theorem adot_eq (z r a b : K) :
    adot z r a b=a*adotF z r a b + b*adotJ z r a b + r^3*adotL z r a b := by
  unfold adot adotF adotJ adotL
  unfold dpx gz gr px py
  ring

theorem adot_read (rz : Reduces O z n) (rr : Reduces O r 0)
    (ra : Reduces O a 0) (rb : Reduces O b 0)
    (sa : Reduces O (N*a) A) (sb : Reduces O (N*b) U) (sc : Reduces O (N*r^3) C) :
    Reduces O (N*adot z r a b) (C*(36*n^3 - 576*n^2) + U) := by
  rw [adot_eq z r a b]
  convert prod sa sb sc (adotF_read rz rr ra rb) (adotJ_read rz rr ra rb)
    (adotL_read rz rr ra rb) using 1
  ring
end QSR.Integration.Ord.AxisField.Lower.CubicI
