import FocusTM
import GateTM
import BandTM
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
namespace CommonTM
open FaceZ





open Time0s Time0t EndW0r CommonTB CommonTL
open CommonTF (Clock frame_x act)
variable {r : Remaining} {E ρ x : K} {χ : ℂ}
variable {d v y : ResidueField O} {p : Panel h O ρ d}

theorem centered0 {F : Type} [Field F] [CharZero F]
    {a b l K0 p r m0 m2 f0 f2 beta : F} (na : a≠0)
    (z : a*(52/9)-4*a*p+2*b*r+a*b*l=0)
    (vg : valGate a b l K0 p r m2 f2 (-9) beta 0 0 0=0)
    (vb : valBand ((-9)*(0+a*b)) a b l p r (-9) 0 (0+a*b) (-2*(a*b)) beta 0 0=0)
    (vf : valFocus a b l K0 p r m0 m2 f0 f2 (-9) beta=0) :
    396*a*b-53*beta^2+104*beta*l=0 := by
  have ne : (-192*a^3)≠0 := by
    norm_num [na]
  apply mul_left_cancel₀ ne
  rw [mul_zero]
  unfold valGate at vg
  unfold valBand at vb
  unfold valFocus at vf
  linear_combination vf-(-9*a*(-81*K0*a^2*b^2 + 81*a^2*b^3*l^2 + 2016*a^2*b^2*beta + 324*a^2*b^2*l*p - 2439*a^2*b^2*l + 3888*a^2*b*p + 18940*a^2*b - 810*a*b^3*l*r + 648*a*b^2*f2 - 2592*a*b^2*m2 - 108*a*b^2*r + 144*a*b*beta^2*l - 144*a*b*beta*l^2 + 248*a*beta^2 + 1456*a*beta*l - 48*a*l^2 + 648*b^3*r^2 - 288*b*beta^2*r + 288*b*beta*l*r - 384*beta*r + 48*l*r)/2)*z-(-3*a*(-27*a*b^3*l + 236*a*b^2 + 54*b^3*r - 32*b*beta^2 + 32*b*beta*l - 128*beta + 16*l)/2)*vg-(-(-270*K0*a^2*b + 243*a^2*b^2*l^2 - 1344*a^2*b*beta - 486*a^2*b*l - 1296*a^2*f0 + 3456*a^2*m0 + 6290*a^2 - 648*a*b^2*l*r + 864*a*b*m2 + 2352*a*b*r + 324*b^2*r^2)/18)*vb

theorem centered1 {F : Type} [Field F] [CharZero F]
    {a b l K0 p r m0 m2 f0 f2 beta : F} (na : a≠0)
    (z : a*(-7796/583)-4*a*p+2*b*r+a*b*l=0)
    (vg : valGate a b l K0 p r m2 f2 (583/5) beta 0 0 0=0)
    (vb : valBand ((583/5)*(0+a*b)) a b l p r (583/5) 0 (0+a*b) (-2*(a*b)) beta 0 0=0)
    (vf : valFocus a b l K0 p r m0 m2 f0 f2 (583/5) beta=0) :
    152456*a*b-217985*beta^2+101510*beta*l=0 := by
  have ne : (-192*a^3/25)≠0 := by
    norm_num [na]
  apply mul_left_cancel₀ ne
  rw [mul_zero]
  unfold valGate at vg
  unfold valBand at vb
  unfold valFocus at vf
  linear_combination vf-(-583*a*(-5247*K0*a^2*b^2 + 5247*a^2*b^3*l^2 + 622944*a^2*b^2*beta + 20988*a^2*b^2*l*p - 524745*a^2*b^2*l + 251856*a^2*b*p + 1035700*a^2*b - 52470*a*b^3*l*r + 41976*a*b^2*f2 - 167904*a*b^2*m2 + 113580*a*b^2*r - 720*a*b*beta^2*l + 720*a*b*beta*l^2 - 1240*a*beta^2 - 7280*a*beta*l + 240*a*l^2 + 41976*b^3*r^2 + 1440*b*beta^2*r - 1440*b*beta*l*r + 1920*beta*r - 240*l*r)/50)*z-(3*a*(-1749*a*b^3*l + 6356*a*b^2 + 3498*b^3*r + 160*b*beta^2 - 160*b*beta*l + 640*beta - 80*l)/10)*vg-(-(-17490*K0*a^2*b + 15741*a^2*b^2*l^2 - 415296*a^2*b*beta + 239814*a^2*b*l - 83952*a^2*f0 + 223872*a^2*m0 - 619258*a^2 - 41976*a*b^2*l*r + 55968*a*b*m2 + 18384*a*b*r + 20988*b^2*r^2)/1166)*vb

end CommonTM
end QSR.Integration.Ord.AxisField.Lower
