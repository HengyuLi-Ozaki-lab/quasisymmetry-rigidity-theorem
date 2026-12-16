import ExtremeTN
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
namespace CommonTO
open FaceZ





section
variable {a A t l c : ℝ}
def low (A a t l c : ℝ) :=
  (52+480/c)*a-32*A*t-2*(l-2*t)*(t^2+4*A)

def high (A a t l c : ℝ) : Prop :=
  (c= -9 ∧ -36*A*t-20*A*l+8*a+2*t^3+3*t^2*l=0) ∨
  (c=583/5 ∧ -8682036*A*t+5184036*A*l+7927160*a-5830*t^3-8745*t^2*l=0)

theorem neg_case (pa : 0<A) (wc : low A a t l (-9)=0)
    (z : 396*A-53*t^2+104*t*l=0)
    (x : -36*A*t-20*A*l+8*a+2*t^3+3*t^2*l=0) : False := by
  unfold low at wc
  have q : 26928*A^2-13768*A*t^2+2227*t^4=0 := by
    linear_combination 624*t*wc+104*t*x+(68*A+9*t^2)*z
  nlinarith only [q,sq_nonneg (2227*t^2-6884*A),sq_pos_of_pos pa]

theorem pos_case (pa : 0<A) (wc : low A a t l (583/5)=0)
    (z : 152456*A-217985*t^2+101510*t*l=0)
    (x : -8682036*A*t+5184036*A*l+7927160*a-5830*t^3-8745*t^2*l=0) :
    a*(l-2*t)<0 := by
  unfold low at wc
  have p : 355527392*A^2-892901812*A*t^2+1660500580*a*t-8724595*t^4=0 := by
    linear_combination 50755*583*t*wc+583*(4*A+t^2)*z
  have v : -790337392416*A^2+250061840820*A*t^2+804686011600*a*t-2498082125*t^4=0 := by
    linear_combination 101510*t*x+1749*(-2964*A+5*t^2)*z
  have q : 13504855562528*A^2-9578633893780*A*t^2-24268982075*t^4=0 := by
    linear_combination (3963580/583)*p-(8179/583)*v
  have hi : A<t^2 := by
    by_contra! h
    nlinarith only [q,sq_pos_of_pos pa,mul_nonneg (sub_nonneg.mpr h) pa.le,
      mul_nonneg (sub_nonneg.mpr h) (sq_nonneg t)]
  have lo : t^2<2*A := by
    by_contra! h
    nlinarith only [q,sq_pos_of_pos pa,sq_nonneg (t^2),mul_nonneg (sub_nonneg.mpr h) pa.le]
  have lt : t*(l-2*t)<0 := by linarith
  have gt : 0<a*t := by
    nlinarith only [p,sq_pos_of_pos pa,sq_nonneg (t^2),mul_pos pa (sub_pos.mpr hi)]
  exact neg_of_mul_neg_left (show a*(l-2*t)*t^2<0 by
    convert mul_neg_of_pos_of_neg gt lt using 1
    ring) (sq_nonneg t)

end

end CommonTO
end QSR.Integration.Ord.AxisField.Lower
