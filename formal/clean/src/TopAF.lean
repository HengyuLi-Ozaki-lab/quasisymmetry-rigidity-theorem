import FinalAE
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace LastAF
open FaceZ





open SmallAB Equal0v EqualAD ConstAE

variable {F : Type} [Field F] [CharZero F] {a b l p q r k3 k4 k5 k6 : F}

noncomputable def topR {F : Type} [Field F] (c w x y U d e : F) :=
  U*c + 4*U*e - 2*U*w^2 + 2*U*w*x + 10*U*w*y - 8*U*x*y + 8*U*y^2 - c + d + 2*w^2 + 3*w*x

noncomputable def topH {F : Type} [Field F] (c w x y U d e : F) :=
  -4*U*c - 8*U*e - 6*U*w^2 - 4*U*w*x + 6*U*w*y + 16*U*x*y - 16*U*y^2 + 2*c + 2*d - e + 6*w^2 - 12*w*x - w*y + 8*x^2 + 2*x*y - y^2

noncomputable def topJ {F : Type} [Field F] (c w x y U d e : F) :=
  -6*U^2*c - 24*U^2*d + 69*U^2*w^2 - 132*U^2*w*x - 90*U^2*w*y + 96*U^2*x^2 - 144*U^2*x*y + 192*U^2*y^2 - 6*U*c - 36*U*d + 3*U*e - 21*U*w^2 - 114*U*w*x + 87*U*w*y + 12*U*x^2 + 30*U*x*y + 3*U*y^2 + 6*c - 12*w^2 + 15*w*x + 9*x^2

noncomputable def stillJ {F : Type} [Field F] (a b k3 k4 k5 k6 w : F) :=
  k3-96*a^3*b+k4*w+(k5+192*a^2)*w^2+k6*w^3

theorem radialHead (hp : 2*p=b*l-8) (hq : q=0) (hr : 2*b*r=a*(b*l-4))
    (w x y t d e : F) :
    radial a b l p q r x d w + corrR a b w x t (t*y) (t*(e+y^2))=
    4*a*topR (a*b) w x y (t^2) d e := by
  unfold FaceZ.radial corrR topR
  linear_combination (a^2*b - 2*a*w^2)*hp + (-6*a*b*w)*hq + (-2*a*b + w^2)*hr

omit [CharZero F] in
theorem downHead (a b w x y t d e : F) :
    corrH a b w x d t (t*y) (t*(e+y^2))=
    t*topH (a*b) w x y (t^2) d e := by
  unfold corrH topH
  ring

theorem higherHead (hp : 2*p=b*l-8) (hq : q=0) (hr : 2*b*r=a*(b*l-4))
    (k3 k4 k5 k6 w x y t d e : F) :
    residual (pol0 a) (pol1 a b q) (pol2 a b l p r) k3 k4 k5 k6 x w +
      corrJ a b l p q r w x d t (t*y) (t*(e+y^2))=
    16*a^2*topJ (a*b) w x y (t^2) d e + stillJ a b k3 k4 k5 k6 w := by
  unfold SmallAB.residual pol0 pol1 pol2 corrJ topJ stillJ
  linear_combination (-48*a^3*b*t^2 + 168*a^2*t^2*w^2 - 288*a^2*t^2*w*y - 72*a^2*w*x)*hp + (396*a^2*b*t^2*w - 432*a^2*b*t^2*y - 108*a^2*b*x)*hq + (96*a^2*b*t^2 - 84*a*t^2*w^2 + 144*a*t^2*w*y + 36*a*w*x)*hr

theorem centerJ0 (a b w : F) :
    topJ (a*b) w (2/3*w) (2/3*w) (-1) (-(2/3)*(a*b+w^2)) (-(2/3)*(a*b+w^2)) = 0 := by
  unfold topJ
  ring

theorem transferStill [Algebra ℂ F] {w : F}
    (tr : Transcendental ℂ w) (a b k3 k4 k5 k6 : ℂ)
    (eq : stillJ (algebraMap ℂ F a) (algebraMap ℂ F b) (algebraMap ℂ F k3)
      (algebraMap ℂ F k4) (algebraMap ℂ F k5) (algebraMap ℂ F k6) w = 0)
    (v : K) : stillJ (algebraMap ℂ K a) (algebraMap ℂ K b) (algebraMap ℂ K k3)
      (algebraMap ℂ K k4) (algebraMap ℂ K k5) (algebraMap ℂ K k6) v = 0 := by
  have e := SmallAB.cubic tr 0 0 0 (k3-96*a^3*b) k4 (k5+192*a^2) k6 0 0
    (x:=0) (by simp) (by
      unfold stillJ at eq
      simpa only [SmallAB.residual,map_zero,map_add,map_sub,map_mul,map_pow,map_ofNat,zero_mul,
        mul_zero,add_zero,zero_add] using eq)
  simp only [zero_mul,add_zero,zero_add] at e
  unfold stillJ
  have p := congrArg (algebraMap ℂ K) e.1
  have q := congrArg (algebraMap ℂ K) e.2.1
  have r := congrArg (algebraMap ℂ K) e.2.2.1
  have s := congrArg (algebraMap ℂ K) e.2.2.2
  simp only [map_zero,map_add,map_sub,map_mul,map_pow,map_ofNat] at p q r s
  linear_combination p + v*q + v^2*r + v^3*s

end LastAF
end QSR.Integration.Ord.AxisField.Lower
