import TermsW0h
import BezoutW0h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 130000000
set_option maxRecDepth 74000

noncomputable def cut0h (r : ℝ) := (13*r-74)/28
noncomputable def rise0h (r p : ℝ) := 5*(r^2-p)/64
noncomputable def u0h (r p q : ℝ) := (5*p + 224*q - 5*r^2 - 64*r - 64)/8
noncomputable def e0h (r q : ℝ) := 4*(q-2*r+24)
noncomputable def b0h (r p q : ℝ) := -(69*p - 144*q - 25*r^2 + 144)/2

theorem eliminate0h (r p q m c : ℝ) (hp : 0 < p)
    (sign : m=0 → rise0h r p ≤ 0)
    (v11 : cf11W0h m (cut0h r) (1-q) (rise0h r p) (u0h r p q) (e0h r q) (b0h r p q) c = 0)
    (v0 : cf0W0h m (cut0h r) (1-q) (rise0h r p) (u0h r p q) (e0h r q) (b0h r p q) c = 0)
    (v10 : cf10W0h m (cut0h r) (1-q) (rise0h r p) (u0h r p q) (e0h r q) (b0h r p q) c = 0)
    (v1 : cf1W0h m (cut0h r) (1-q) (rise0h r p) (u0h r p q) (e0h r q) (b0h r p q) c = 0)
    (v2 : cf2W0h m (cut0h r) (1-q) (rise0h r p) (u0h r p q) (e0h r q) (b0h r p q) c = 0)
    (v9 : cf9W0h m (cut0h r) (1-q) (rise0h r p) (u0h r p q) (e0h r q) (b0h r p q) c = 0)
    : False := by
  simp only [cut0h,rise0h,u0h,e0h,b0h,cf0W0h,cf1W0h,cf2W0h,cf9W0h,cf10W0h,cf11W0h] at *
  have hm : 12*m+37*p-15*r^2=0 := by linear_combination -v11/8
  have nm : m ≠ 0 := by
    intro zz
    have bad := sign zz
    linarith only [bad,hm,zz,hp]
  have h0 := (mul_eq_zero.mp v0).resolve_left (pow_ne_zero _ nm)
  have h1 := (mul_eq_zero.mp v1).resolve_left (neg_ne_zero.mpr (pow_ne_zero _ nm))
  have h2 := (mul_eq_zero.mp v2).resolve_left (pow_ne_zero _ nm)
  have em : m = -37*p/12 + 5*r^2/4 := by linear_combination (-1/96) * v11
  have eq : q = -5*p/224 + 921*r^2/10976 - 649*r/686 + 3637/686 := by linear_combination (1/28) * h0
  have ec : c = 312*m*r/7 - 1916*m/7 - 5*p*q/16 + 3883*p*r/56 - 5511*p/14 + 16*q^2 + 5*q*r^2/16 - 32*q - 1595*r^3/56 + 2255*r^2/14 + 16 := by linear_combination (1/8) * v10
  subst c q m
  apply nonzero0h r p
  · linear_combination (-60236288) * h1
  · linear_combination (9604) * h2
  · linear_combination (-65856) * v9

end QSR.Integration.Ord.AxisField.Lower
