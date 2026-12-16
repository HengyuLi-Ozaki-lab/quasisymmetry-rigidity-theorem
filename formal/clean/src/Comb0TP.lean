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

theorem hinge0 {F : Type} [Field F] [CharZero F]
    {a b l K0 p r m0 m2 f0 f2 n beta eta : F} (na : a≠0)
    (z : a*(52/9)-4*a*p+2*b*r+a*b*l=0)
    (vg : valGate a b l K0 p r m2 f2 (-9) beta 0 0 0=0)
    (vb : valBand ((-9)*(eta+a*b)) a b l p r (-9) eta (eta+a*b) (-2*(a*b)) beta 0 0=0)
    (vo : valOriginGlint a b l K0 p r m0 m2 f0 f2 (-9)=0)
    (vf : calcF a b l K0 p r m0 m2 f0 f2 (-9) beta eta=0)
    (vu : calcG a b l K0 p r m0 m2 f0 f2 n (-9) beta eta=0) :
    polyH0 a b l K0 r m2 f2 beta=0 ∧ polyG0 a b l K0 r m0 m2 n beta=0 ∧
      polyF0 a b l r beta=0 := by
  unfold valGate at vg
  unfold valBand at vb
  unfold valOriginGlint at vo
  unfold calcF at vf
  unfold calcG at vu
  refine ⟨?_,?_,?_⟩
  · have ns : (-1/2:F)≠0 := by norm_num [na]
    apply mul_left_cancel₀ ns
    rw [mul_zero]
    unfold polyH0
    linear_combination (1)*vg + (9*(-5*a*l + 6*r)/2)*z
  · have ns : (3*a^3/4:F)≠0 := by norm_num [na]
    apply mul_left_cancel₀ ns
    rw [mul_zero]
    unfold polyG0
    linear_combination (1)*vu + (3*a^2*(10935*K0*a^2*b^2 + 14580*K0*a*b*eta + 15309*a^2*b^3*l^2 + 163296*a^2*b^2*beta - 16038*a^2*b^2*l*p - 155007*a^2*b^2*l + 52488*a^2*b*f0 - 139968*a^2*b*m0 + 135864*a^2*b*p + 288776*a^2*b - 34992*a*b^3*l*r - 34992*a*b^2*m2 + 32076*a*b^2*p*r + 46116*a*b^2*r + 18144*a*b*beta^2*l + 217728*a*b*beta*eta - 18144*a*b*beta*l^2 - 241380*a*b*eta*l - 19008*a*beta^2*p - 4480*a*beta^2 + 19008*a*beta*l*p + 24640*a*beta*l + 69984*a*eta*f0 - 186624*a*eta*m0 + 285120*a*eta*p + 615648*a*eta + 1440*a*l^2 + 8748*b^3*r^2 - 5184*b*beta^2*r + 5184*b*beta*l*r - 46656*b*eta*m2 - 29808*b*eta*r - 5760*beta*r + 2880*l*r)/80)*z + (3*a^2*(-729*a*b^3*l + 6372*a*b^2 + 1458*b^3*r - 864*b*beta^2 + 864*b*beta*l + 12960*b*eta - 640*beta + 320*l)/80)*vg + (a^2*(-1215*K0*a*b - 18144*a*b*beta - 2565*a*b*l - 5832*a*f0 + 15552*a*m0 + 8056*a + 3888*b*m2 + 8964*b*r)/360)*vb + ((-27*a*b^2*l - 164*a*b + 54*b^2*r - 32*beta^2 + 32*beta*l)/240)*vo
  · have ns : (24*a^3/5:F)≠0 := by norm_num [na]
    apply mul_left_cancel₀ ns
    rw [mul_zero]
    unfold polyF0
    linear_combination (1)*vf + (9*(-405*K0*a^3*b^2 - 540*K0*a^2*b*eta + 405*a^3*b^3*l^2 + 10080*a^3*b^2*beta + 1620*a^3*b^2*l*p - 12195*a^3*b^2*l + 19440*a^3*b*p + 108956*a^3*b - 4050*a^2*b^3*l*r - 270*a^2*b^2*eta*l^2 + 3240*a^2*b^2*f2 - 12960*a^2*b^2*m2 - 540*a^2*b^2*r + 720*a^2*b*beta^2*l + 13440*a^2*b*beta*eta - 720*a^2*b*beta*l^2 + 2160*a^2*b*eta*l*p - 13500*a^2*b*eta*l + 1240*a^2*beta^2 + 7280*a^2*beta*l + 25920*a^2*eta*p + 28568*a^2*eta - 240*a^2*l^2 + 3240*a*b^3*r^2 - 2160*a*b^2*eta*l*r - 1440*a*b*beta^2*r + 1440*a*b*beta*l*r + 4320*a*b*eta*f2 - 17280*a*b*eta*m2 - 6240*a*b*eta*r - 1920*a*beta*r + 240*a*l*r + 1080*b^2*eta*r^2)/10)*z + (3*a*(-27*a*b^3*l + 236*a*b^2 + 54*b^3*r - 32*b*beta^2 + 32*b*beta*l + 480*b*eta - 128*beta + 16*l)/2)*vg + ((-1350*K0*a^2*b + 1215*a^2*b^2*l^2 - 6720*a^2*b*beta - 2430*a^2*b*l - 6480*a^2*f0 + 17280*a^2*m0 + 21946*a^2 - 3240*a*b^2*l*r + 4320*a*b*m2 + 11760*a*b*r + 1620*b^2*r^2)/90)*vb

end CommonTP
end QSR.Integration.Ord.AxisField.Lower
