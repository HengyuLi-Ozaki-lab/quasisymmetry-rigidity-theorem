import PhysicalTC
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
namespace CommonTD
open FaceZ





noncomputable def height {F : Type} [Field F] (a b l p5 p6 p7 p8 p9 p11 p12 p14 X : F) : F :=
  3*X^2*a^2 + 6*X*a^2*b*l + 32*X*a^2 - 12*X*a*b*p8 + 6*a^2*b^2*l^2 + 32*a^2*b*l - 32*a^2*b*p5 - 96*a^2*p12 + 256*a^2*p9 - 80*a^2 - 24*a*b^2*l*p8 - 320*a*b*p11 + 96*a*b*p14 - 48*a*b*p7^2 - 96*a*b*p8 + 24*b^2*p8^2

noncomputable def first {F : Type} [Field F] (R Z E X : F) : F :=
  8*E*R^2 + 32*E*R + 40*R^3*Z^2 + R^2*X + 80*R^2*Z^2 + 4*R^2 + 40*R*Z^2 + 8*R

noncomputable def term2 {F : Type} [Field F] (R Z E : F) : F :=
  2304*E^2*R^2 + 1920*E^2*R - 2304*E*R^4*Z^2 + 23040*E*R^3*Z^2 + 37056*E*R^2*Z^2 + 1152*E*R^2 + 11904*E*R*Z^2 + 768*E*R + 768*E*Z^2 - 1728*E + 25344*R^5*Z^4 + 56576*R^4*Z^4 + 2688*R^4*Z^2 + 51200*R^3*Z^4 + 7680*R^3*Z^2 + 42304*R^2*Z^4 + 7488*R^2*Z^2 + 30592*R*Z^4 + 3264*R*Z^2 + 8256*Z^4 + 768*Z^2

noncomputable def sigma {F : Type} [Field F] (a b l p5 p6 p7 p8 p9 p11 p12 p14 R Z E : F) : F :=
  -1104*E^2*R^2*a^4 - 5664*E^2*R*a^4 + 2304*E^2*a^4 + 32*E*R^4*Z^2*a^4 + 256*E*R^3*Z^2*a^4 - 3408*E*R^2*Z^2*a^4 + 192*E*R^2*a^4*b*l - 528*E*R^2*a^4*p6 - 1008*E*R^2*a^4 + 240*E*R^2*a^3*b*p8 - 2816*E*R*Z^2*a^4 - 144*E*R*a^4*b*l + 1536*E*R*a^4*p6 - 2880*E*R*a^4 - 864*E*R*a^3*b*p8 + 192*E*Z^2*a^4 + 720*E*a^4 + 9376*R^5*Z^4*a^4 + 22544*R^4*Z^4*a^4 - 76*R^4*Z^2*a^4*b*l + 304*R^4*Z^2*a^4*p6 + 976*R^4*Z^2*a^4 - 152*R^4*Z^2*a^3*b*p8 + 17440*R^3*Z^4*a^4 - 148*R^3*Z^2*a^4*b*l + 1792*R^3*Z^2*a^4*p6 + 480*R^3*Z^2*a^4 - 1016*R^3*Z^2*a^3*b*p8 + 3216*R^2*Z^4*a^4 - 104*R^2*Z^2*a^4*b*l + 2816*R^2*Z^2*a^4*p6 - 1808*R^2*Z^2*a^4 - 1648*R^2*Z^2*a^3*b*p8 + 9*R^2*a^4*b^2*l^2 - 48*R^2*a^4*b*l*p6 + 48*R^2*a^4*b*l - 72*R^2*a^4*b*p5 - 216*R^2*a^4*p12 + 264*R^2*a^4*p6^2 + 216*R^2*a^4*p6 + 576*R^2*a^4*p9 - 408*R^2*a^4 - 720*R^2*a^3*b*p11 + 216*R^2*a^3*b*p14 - 384*R^2*a^3*b*p6*p8 - 108*R^2*a^3*b*p7^2 - 336*R^2*a^3*b*p8 + 180*R^2*a^2*b^2*p8^2 - 2592*R*Z^4*a^4 + 1200*R*Z^2*a^4*p6 - 992*R*Z^2*a^4 - 720*R*Z^2*a^3*b*p8 - 36*R*a^4*b*l + 384*R*a^4*p6 - 384*R*a^4 - 216*R*a^3*b*p8 - 1536*Z^4*a^4 + 192*Z^2*a^4 + 144*a^4

theorem collapse {F : Type} [Field F] (a b l p5 p6 p7 p8 p9 p11 p12 p14 R Z T : F) :
    CommonTC.face a (a*b) l (-R) p5 p6 p7 p8 p9 p11 p12 p14 1 1 1 R (2*R^2) (6*R^3)
      (-2*a*T) (-2*a*T) ((1+R)*1*(-2*a*T)) ((1+2*R)*(1+R)*1*(-2*a*T)) Z =
      sigma a b l p5 p6 p7 p8 p9 p11 p12 p14 R Z (T^2) := by
  unfold CommonTC.face CommonTC.faceCore CommonTC.faceDeep CommonTC.faceLo3
    CommonTC.faceLo4 CommonTC.faceLo5 CommonTC.faceLo6 sigma
  ring

theorem relation {F : Type} [Field F] [CharZero F] {a b l p5 p6 p7 p8 p9 p11 p12 p14 R Z E X H : F}
    (na : a≠0) (nr : R≠0)
    (hx : a*X-4*a*p6+2*b*p8+a*b*l=0)
    (hh : height a b l p5 p6 p7 p8 p9 p11 p12 p14 X=2*a^2*H)
    (zero : sigma a b l p5 p6 p7 p8 p9 p11 p12 p14 R Z E=0) (pr : first R Z E X=0) :
    18*R^2*H+term2 R Z E=0 := by
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 na) nr)
  unfold height at hh
  unfold first at pr
  unfold sigma at zero
  unfold term2
  linear_combination 4*R*zero -a^3*(-840*E*R*a + 288*E*a + 304*R^3*Z^2*a + 232*R^2*Z^2*a + 39*R*X*a - 304*R*Z^2*a + 30*R*a*b*l - 228*R*a - 12*R*b*p8 - 360*Z^2*a + 72*a)*pr -(528*E*R^3*a^3 - 1536*E*R^2*a^3 - 304*R^5*Z^2*a^3 - 1792*R^4*Z^2*a^3 - 66*R^3*X*a^3 - 2816*R^3*Z^2*a^3 - 18*R^3*a^3*b*l - 264*R^3*a^3*p6 - 216*R^3*a^3 + 252*R^3*a^2*b*p8 - 1200*R^2*Z^2*a^3 - 384*R^2*a^3)*hx - 9*a^2*R^3*hh

end CommonTD
end QSR.Integration.Ord.AxisField.Lower
