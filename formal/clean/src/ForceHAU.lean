import WaveAU
import LinHAP
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.RawAU
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 700000000
set_option maxRecDepth 172000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH MixedAK RawAP


variable {F : Type} [_root_.Field F]
noncomputable def curvedH (a b lam w t r5 r6 r7 r8 s z n dp df dj dz dz1 dz2 dz3 cp cf cj cz cz1 cz2 cz3 : F) :=
  -48*a^4*cf - 24*a^4*cj + 576*a^4*cp - 96*a^4*dp^2 - 108*a^2*cf*t*w*z + 48*a^2*cp*n*t*w*z - 30*a^2*cp*s*t^2*w + 24*a^2*cp*t^2*z - 144*a^2*cp*t*w*z - 384*a^2*cz*t*w + 12*a^2*cz1*t^2 - 168*a^2*cz1*t*w - 6*a^2*cz2*t^2 + 156*a^2*cz2*t*w + 24*a^2*cz3*t*w - 108*a^2*df*dz*t*w + 24*a^2*dp*dz*t^2 - 240*a^2*dp*dz*t*w + 48*a^2*dp*dz1*t*w

theorem forceH {vZ vn va vb vlam vw vt vr5 vr6 vr7 vr8 up uf uj vs uz uz1 uz2 uz3 Dp Df Dj Dz Dz1 Dz2 Dz3 : K}
    {a b lam w t r5 r6 r7 r8 s z dp df dj dz dz1 dz2 dz3 cp cf cj cz cz1 cz2 cz3 : ResidueField O}
    (ha : Wave2 O η va va 0 a 0 0)
    (hb : Wave2 O η vb vb 0 b 0 0)
    (hlam : Wave2 O η vlam vlam 0 lam 0 0)
    (hw : Wave2 O η vw vw 0 w 0 0)
    (ht : Wave2 O η vt vt 0 t 0 0)
    (hr5 : Wave2 O η vr5 vr5 0 r5 0 0)
    (hr6 : Wave2 O η vr6 vr6 0 r6 0 0)
    (hr7 : Wave2 O η vr7 vr7 0 r7 0 0)
    (hr8 : Wave2 O η vr8 vr8 0 r8 0 0)
    (hp : Wave2 O η up (-2) Dp (-2) dp cp)
    (hf : Wave2 O η uf 8 Df 8 df cf)
    (hj : Wave2 O η uj (-48) Dj (-48) dj cj)
    (hs : Wave2 O η vs vs 0 s 0 0)
    (hz : Wave2 O η uz vZ Dz z dz cz)
    (hz1 : Wave2 O η uz1 (vZ*(vn+2)) Dz1 (z*(n+2)) dz1 cz1)
    (hz2 : Wave2 O η uz2 (4*vn*vZ) Dz2 (4*n*z) dz2 cz2)
    (hz3 : Wave2 O η uz3 0 Dz3 0 dz3 cz3)
    : Wave2 O η (coefficientH2j va vb vlam vw vt vr5 vr6 vr7 vr8 up uf uj vs uz uz1 uz2 uz3)
      (coefficientH2j va vb vlam vw vt vr5 vr6 vr7 vr8 (-2) 8 (-48) vs vZ (vZ*(vn+2)) (4*vn*vZ) 0)
      (RawAP.slopeH va vb vlam vw vt vr5 vr6 vr7 vr8 vs vZ vn Dp Df Dj Dz Dz1 Dz2 Dz3)
      (coefficientH2j a b lam w t r5 r6 r7 r8 (-2) 8 (-48) s z (z*(n+2)) (4*n*z) 0)
      (RawAP.slopeH a b lam w t r5 r6 r7 r8 s z n dp df dj dz dz1 dz2 dz3)
      (curvedH a b lam w t r5 r6 r7 r8 s z n dp df dj dz dz1 dz2 dz3 cp cf cj cz cz1 cz2 cz3) := by
  unfold coefficientH2j RawAP.slopeH curvedH
  convert (((((((Wave2.nat O η 96).mul ((ha.pow4).mul (hp.pow2))).neg).add ((Wave2.nat O η 192).mul ((ha.pow4).mul hp))).add ((((Wave2.nat O η 48).mul ((ha.pow4).mul hf)).neg).add (((Wave2.nat O η 24).mul ((ha.pow4).mul hj)).neg))).add ((((((Wave2.nat O η 30).mul ((ha.pow2).mul hw)).mul ((ht.pow2).mul (hp.mul hs))).neg).add ((((Wave2.nat O η 84).mul (ha.pow2)).mul (hw.mul ((ht.pow2).mul hs))).neg)).add (((((Wave2.nat O η 240).mul ((ha.pow2).mul hw)).mul (ht.mul (hp.mul hz))).neg).add (((Wave2.nat O η 48).mul ((ha.pow2).mul hw)).mul (ht.mul (hp.mul hz1)))))).add (((((((Wave2.nat O η 108).mul ((ha.pow2).mul hw)).mul (ht.mul (hf.mul hz))).neg).add ((((Wave2.nat O η 72).mul (ha.pow2)).mul (hw.mul (ht.mul hz1))).neg)).add ((((Wave2.nat O η 156).mul (ha.pow2)).mul (hw.mul (ht.mul hz2))).add (((Wave2.nat O η 24).mul (ha.pow2)).mul (hw.mul (ht.mul hz3))))).add (((((Wave2.nat O η 24).mul (ha.pow2)).mul ((ht.pow2).mul (hp.mul hz))).add (((Wave2.nat O η 48).mul (ha.pow2)).mul ((ht.pow2).mul hz))).add ((((Wave2.nat O η 12).mul (ha.pow2)).mul ((ht.pow2).mul hz1)).add ((((Wave2.nat O η 6).mul (ha.pow2)).mul ((ht.pow2).mul hz2)).neg))))) using 1 <;> push_cast <;> ring

end QSR.Integration.Ord.AxisField.Lower.RawAU
