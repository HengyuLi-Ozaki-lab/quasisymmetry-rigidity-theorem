import FocusFTP
import FocusGTP
import DefsTP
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
namespace CommonTP
open FaceZ





open Time0s Time0t EndW0r CommonTB CommonTL
open CommonTF (Clock frame_x act)
variable {r : Remaining} {E ρ x : K} {χ : ℂ}
variable {d v y : ResidueField O} {p : Panel h O ρ d}
open CommonTM
set_option maxHeartbeats 2800000000

theorem hinge1 {F : Type} [Field F] [CharZero F]
    {a b l K0 p r m0 m2 f0 f2 n beta eta : F} (na : a≠0)
    (z : a*(-7796/583)-4*a*p+2*b*r+a*b*l=0)
    (vg : valGate a b l K0 p r m2 f2 (583/5) beta 0 0 0=0)
    (vb : valBand ((583/5)*(eta+a*b)) a b l p r (583/5) eta (eta+a*b) (-2*(a*b)) beta 0 0=0)
    (vo : valOriginGlint a b l K0 p r m0 m2 f0 f2 (583/5)=0)
    (vf : calcF a b l K0 p r m0 m2 f0 f2 (583/5) beta eta=0)
    (vu : calcG a b l K0 p r m0 m2 f0 f2 n (583/5) beta eta=0) :
    polyH1 a b l K0 r m2 f2 beta=0 ∧ polyG1 a b l K0 r m0 m2 n beta=0 ∧
      polyF1 a b l r beta=0 := by
  unfold valGate at vg
  unfold valBand at vb
  unfold valOriginGlint at vo
  unfold calcF at vf
  unfold calcG at vu
  refine ⟨?_,?_,?_⟩
  · have ns : (1/10:F)≠0 := by norm_num [na]
    apply mul_left_cancel₀ ns
    rw [mul_zero]
    unfold polyH1
    linear_combination (1)*vg + (-583*(-5*a*l + 6*r)/10)*z
  · have ns : (3*a^3/70300:F)≠0 := by norm_num [na]
    apply mul_left_cancel₀ ns
    rw [mul_zero]
    unfold polyG1
    linear_combination (1)*vu + (-583*a^2*(137655045*K0*a^2*b^2 + 183540060*K0*a*b*eta + 192717063*a^2*b^3*l^2 + 9805761504*a^2*b^2*beta - 201894066*a^2*b^2*l*p - 6666979869*a^2*b^2*l + 660744216*a^2*b*f0 - 1761984576*a^2*b*m0 + 773044008*a^2*b*p - 6629138120*a^2*b - 440496144*a*b^3*l*r - 440496144*a*b^2*m2 + 403788132*a*b^2*p*r - 268877268*a*b^2*r - 17629920*a*b*beta^2*l + 13074348672*a*b*beta*eta + 17629920*a*b*beta*l^2 - 6026179500*a*b*eta*l + 18469440*a*beta^2*p - 3953280*a*beta^2 - 18469440*a*beta*l*p + 18125760*a*beta*l + 880992288*a*eta*f0 - 2349312768*a*eta*m0 - 2596803264*a*eta*p - 1090074336*a*eta + 1012320*a*l^2 + 110124036*b^3*r^2 + 5037120*b*beta^2*r - 5037120*b*beta*l*r - 587328192*b*eta*m2 - 234645840*b*eta*r - 4049280*beta*r + 2024640*l*r)/843600)*z + (3*a^2*(-9177003*a*b^3*l + 33349932*a*b^2 + 18354006*b^3*r + 839520*b*beta^2 - 839520*b*beta*l - 118036512*b*eta - 449920*beta + 224960*l)/56240)*vg + (a^2*(15295005*K0*a*b + 1089529056*a*b*beta - 708745521*a*b*l + 73416024*a*f0 - 195776064*a*m0 - 577585480*a - 48944016*b*m2 + 39464436*b*r)/3278792)*vb + (-(-5247*a*b^2*l + 75308*a*b + 10494*b^2*r + 480*beta^2 - 480*beta*l)/33744)*vo
  · have ns : (-288*a^3/17575:F)≠0 := by norm_num [na]
    apply mul_left_cancel₀ ns
    rw [mul_zero]
    unfold polyF1
    linear_combination (1)*vf + (583*(-3688641*K0*a^3*b^2 - 4918188*K0*a^2*b*eta + 3688641*a^3*b^3*l^2 + 437929632*a^3*b^2*beta + 14754564*a^3*b^2*l*p - 368895735*a^3*b^2*l + 177054768*a^3*b*p + 698654860*a^3*b - 36886410*a^2*b^3*l*r - 2459094*a^2*b^2*eta*l^2 + 29509128*a^2*b^2*f2 - 118036512*a^2*b^2*m2 + 79846740*a^2*b^2*r - 506160*a^2*b*beta^2*l + 583906176*a^2*b*beta*eta + 506160*a^2*b*beta*l^2 + 19672752*a^2*b*eta*l*p - 334867020*a^2*b*eta*l - 871720*a^2*beta^2 - 5117840*a^2*beta*l + 236073024*a^2*eta*p + 218913400*a^2*eta + 168720*a^2*l^2 + 29509128*a*b^3*r^2 - 19672752*a*b^2*eta*l*r + 1012320*a*b*beta^2*r - 1012320*a*b*beta*l*r + 39345504*a*b*eta*f2 - 157382016*a*b*eta*m2 - 207525600*a*b*eta*r + 1349760*a*beta*r - 168720*a*l*r + 9836376*b^2*eta*r^2)/35150)*z + (-3*a*(-1749*a*b^3*l + 6356*a*b^2 + 3498*b^3*r + 160*b*beta^2 - 160*b*beta*l - 22496*b*eta + 640*beta - 80*l)/10)*vg + ((-12295470*K0*a^2*b + 11065923*a^2*b^2*l^2 - 291953088*a^2*b*beta + 168589242*a^2*b*l - 59018256*a^2*f0 + 157382016*a^2*m0 - 415710214*a^2 - 29509128*a*b^2*l*r + 39345504*a*b*m2 + 12923952*a*b*r + 14754564*b^2*r^2)/819698)*vb

end CommonTP
end QSR.Integration.Ord.AxisField.Lower
