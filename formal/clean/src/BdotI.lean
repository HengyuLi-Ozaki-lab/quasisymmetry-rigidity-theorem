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


noncomputable def bdotF (z r a b : K) : K := (((((-32)+((-16)*b))+(((-8)*(a^2))+(8*z)))+(((32*a)+((-13824)*((r^4)*(z^2))))+(((-912)*((r^2)*(z^2)))+((-240)*(r*z)))))+(((((-48)*((r^2)*(z^3)))+((-4)*(a*z)))+((32*(r*(z^2)))+(1152*(z*(r^2)))))+(((7488*((r^3)*(z^2)))+(((-576)*a)*(z*(r^2))))+(((4*a)*(r*(z^2)))+((144*a)*(r*z))))))

theorem bdotF_read (rz : Reduces O z n) (rr : Reduces O r 0)
    (ra : Reduces O a 0) (rb : Reduces O b 0) :
    Reduces O (bdotF z r a b) (8*n - 32) := by
  have t := ((((((num O 32).neg).add (((num O 16).neg).mul rb)).add ((((num O 8).neg).mul (ra.pow 2)).add ((num O 8).mul rz))).add ((((num O 32).mul ra).add (((num O 13824).neg).mul ((rr.pow 4).mul (rz.pow 2)))).add ((((num O 912).neg).mul ((rr.pow 2).mul (rz.pow 2))).add (((num O 240).neg).mul (rr.mul rz))))).add ((((((num O 48).neg).mul ((rr.pow 2).mul (rz.pow 3))).add (((num O 4).neg).mul (ra.mul rz))).add (((num O 32).mul (rr.mul (rz.pow 2))).add ((num O 1152).mul (rz.mul (rr.pow 2))))).add ((((num O 7488).mul ((rr.pow 3).mul (rz.pow 2))).add ((((num O 576).neg).mul ra).mul (rz.mul (rr.pow 2)))).add ((((num O 4).mul ra).mul (rr.mul (rz.pow 2))).add (((num O 144).mul ra).mul (rr.mul rz))))))
  norm_num only [mul_zero,zero_mul,zero_add,add_zero,neg_zero] at t
  unfold bdotF
  convert t using 1 <;> ring

noncomputable def bdotJ (z r a b : K) : K := ((24+((-4)*z))+(((-384)*(z*(r^2)))+((4*(r*(z^2)))+(96*(r*z)))))

theorem bdotJ_read (rz : Reduces O z n) (rr : Reduces O r 0)
    (ra : Reduces O a 0) (rb : Reduces O b 0) :
    Reduces O (bdotJ z r a b) (24 - 4*n) := by
  have t := (((num O 24).add (((num O 4).neg).mul rz)).add ((((num O 384).neg).mul (rz.mul (rr.pow 2))).add (((num O 4).mul (rr.mul (rz.pow 2))).add ((num O 96).mul (rr.mul rz)))))
  norm_num only [mul_zero,zero_mul,zero_add,add_zero,neg_zero] at t
  unfold bdotJ
  convert t using 1 <;> ring

noncomputable def bdotL (z r a b : K) : K := (((((-4608)*(z^2))+(48*(z^4)))+((2208*(z^3))+((-110592)*((r^3)*(z^3)))))+((((-23040)*(r*(z^3)))+((-2304)*((r^2)*(z^4))))+((9216*(r*(z^2)))+(96768*((r^2)*(z^3))))))

theorem bdotL_read (rz : Reduces O z n) (rr : Reduces O r 0)
    (ra : Reduces O a 0) (rb : Reduces O b 0) :
    Reduces O (bdotL z r a b) (48*n^4 + 2208*n^3 - 4608*n^2) := by
  have t := ((((((num O 4608).neg).mul (rz.pow 2)).add ((num O 48).mul (rz.pow 4))).add (((num O 2208).mul (rz.pow 3)).add (((num O 110592).neg).mul ((rr.pow 3).mul (rz.pow 3))))).add (((((num O 23040).neg).mul (rr.mul (rz.pow 3))).add (((num O 2304).neg).mul ((rr.pow 2).mul (rz.pow 4)))).add (((num O 9216).mul (rr.mul (rz.pow 2))).add ((num O 96768).mul ((rr.pow 2).mul (rz.pow 3))))))
  norm_num only [mul_zero,zero_mul,zero_add,add_zero,neg_zero] at t
  unfold bdotL
  convert t using 1 <;> ring

theorem bdot_eq (z r a b : K) :
    bdot z r a b=a*bdotF z r a b + b*bdotJ z r a b + r^3*bdotL z r a b := by
  unfold bdot bdotF bdotJ bdotL
  unfold rowQ eqQ2g dpy gz gr px py
  ring

theorem bdot_read (rz : Reduces O z n) (rr : Reduces O r 0)
    (ra : Reduces O a 0) (rb : Reduces O b 0)
    (sa : Reduces O (N*a) A) (sb : Reduces O (N*b) U) (sc : Reduces O (N*r^3) C) :
    Reduces O (N*bdot z r a b) (A*(8*n - 32) + C*(48*n^4 + 2208*n^3 - 4608*n^2) + U*(24 - 4*n)) := by
  rw [bdot_eq z r a b]
  convert prod sa sb sc (bdotF_read rz rr ra rb) (bdotJ_read rz rr ra rb)
    (bdotL_read rz rr ra rb) using 1
  ring
end QSR.Integration.Ord.AxisField.Lower.CubicI
