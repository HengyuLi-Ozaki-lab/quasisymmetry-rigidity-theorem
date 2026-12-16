import ValuesTO
import SignTO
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





open CommonTL Time0s Time0t CommonTN

theorem pair0 {a b l K0 p r m0 m2 f0 f2 t : ℝ} (na : a≠0)
    (xi : a*(52/9)-4*a*p+2*b*r+a*b*l=0)
    (hh : CommonTD.height a b l K0 p 0 r m0 m2 f0 f2 (52/9)=2*a^2*(-320/27))
    (bd : CommonTM.valBand ((-9)*(a*b)) a b l p r (-9) 0 (a*b) (-2*(a*b)) t 0 0=0)
    (r3 : valueR3 a b l p r t (1/(-9)) ((l-2*t)/2)=0)
    (h6 : valueH6 a b l K0 p r m0 m2 f0 f2 t (1/(-9))=0) :
    low (a*b) a t l (-9)=0 ∧ -36*(a*b)*t-20*(a*b)*l+8*a+2*t^3+3*t^2*l=0 := by
  unfold CommonTD.height at hh
  unfold CommonTM.valBand at bd
  unfold valueR3 at r3
  unfold valueH6 at h6
  unfold low
  constructor
  · have nv : (-2*a^2:ℝ)≠0 := by norm_num [na]
    apply mul_left_cancel₀ nv
    rw [mul_zero]
    linear_combination (1)*r3 + (8*a^2)*xi
  · have nv : (4*a^2/3:ℝ)≠0 := by norm_num [na]
    apply mul_left_cancel₀ nv
    rw [mul_zero]
    linear_combination (1)*h6 + (a*(-567*a*b*l - 1268*a + 486*b*r)/36)*xi + (3*a/8)*hh + (-(-3*a*l + 2*r)/54)*bd

theorem pair1 {a b l K0 p r m0 m2 f0 f2 t : ℝ} (na : a≠0)
    (xi : a*(-7796/583)-4*a*p+2*b*r+a*b*l=0)
    (hh : CommonTD.height a b l K0 p 0 r m0 m2 f0 f2 (-7796/583)=2*a^2*(-3842240/339889))
    (bd : CommonTM.valBand ((583/5)*(a*b)) a b l p r (583/5) 0 (a*b) (-2*(a*b)) t 0 0=0)
    (r3 : valueR3 a b l p r t (1/(583/5)) ((l-2*t)/2)=0)
    (h6 : valueH6 a b l K0 p r m0 m2 f0 f2 t (1/(583/5))=0) :
    low (a*b) a t l (583/5)=0 ∧ -8682036*(a*b)*t+5184036*(a*b)*l+7927160*a-5830*t^3-8745*t^2*l=0 := by
  unfold CommonTD.height at hh
  unfold CommonTM.valBand at bd
  unfold valueR3 at r3
  unfold valueH6 at h6
  unfold low
  constructor
  · have nv : (-2*a^2:ℝ)≠0 := by norm_num [na]
    apply mul_left_cancel₀ nv
    rw [mul_zero]
    linear_combination (1)*r3 + (8*a^2)*xi
  · have nv : (12*a^2/339889:ℝ)≠0 := by norm_num [na]
    apply mul_left_cancel₀ nv
    rw [mul_zero]
    linear_combination (1)*h6 + (a*(-36729*a*b*l - 38876*a + 31482*b*r)/2332)*xi + (3*a/8)*hh + (-75*(-3*a*l + 2*r)/679778)*bd

end CommonTO
end QSR.Integration.Ord.AxisField.Lower
