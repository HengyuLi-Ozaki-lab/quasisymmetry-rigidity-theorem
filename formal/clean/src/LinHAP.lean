import DefsAP
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.RawAP
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 700000000
set_option maxRecDepth 172000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH MixedAK

variable {F : Type} [_root_.Field F]
noncomputable def slopeH (a b lam w t r5 r6 r7 r8 s z n dp df dj dz dz1 dz2 dz3 : F) :=
  -48*a^4*df - 24*a^4*dj + 576*a^4*dp - 108*a^2*df*t*w*z + 48*a^2*dp*n*t*w*z - 30*a^2*dp*s*t^2*w + 24*a^2*dp*t^2*z - 144*a^2*dp*t*w*z - 384*a^2*dz*t*w + 12*a^2*dz1*t^2 - 168*a^2*dz1*t*w - 6*a^2*dz2*t^2 + 156*a^2*dz2*t*w + 24*a^2*dz3*t*w

theorem waveH {vZ vn va vb vlam vw vt vr5 vr6 vr7 vr8 up uf uj vs uz uz1 uz2 uz3 : K} {a b lam w t r5 r6 r7 r8 s z dp df dj dz dz1 dz2 dz3 : ResidueField O}
    (ha : Wave O η va va a 0)
    (hb : Wave O η vb vb b 0)
    (hlam : Wave O η vlam vlam lam 0)
    (hw : Wave O η vw vw w 0)
    (ht : Wave O η vt vt t 0)
    (hr5 : Wave O η vr5 vr5 r5 0)
    (hr6 : Wave O η vr6 vr6 r6 0)
    (hr7 : Wave O η vr7 vr7 r7 0)
    (hr8 : Wave O η vr8 vr8 r8 0)
    (hp : Wave O η up (-2) (-2) dp)
    (hf : Wave O η uf 8 8 df)
    (hj : Wave O η uj (-48) (-48) dj)
    (hs : Wave O η vs vs s 0)
    (hz : Wave O η uz vZ z dz)
    (hz1 : Wave O η uz1 (vZ*(vn+2)) (z*(n+2)) dz1)
    (hz2 : Wave O η uz2 (4*vn*vZ) (4*n*z) dz2)
    (hz3 : Wave O η uz3 0 0 dz3)
    : Wave O η (coefficientH2j va vb vlam vw vt vr5 vr6 vr7 vr8 up uf uj vs uz uz1 uz2 uz3)
      (coefficientH2j va vb vlam vw vt vr5 vr6 vr7 vr8 (-2) 8 (-48) vs vZ (vZ*(vn+2)) (4*vn*vZ) 0)
      (coefficientH2j a b lam w t r5 r6 r7 r8 (-2) 8 (-48) s z (z*(n+2)) (4*n*z) 0)
      (slopeH a b lam w t r5 r6 r7 r8 s z n dp df dj dz dz1 dz2 dz3) := by
  unfold coefficientH2j slopeH
  convert (((((((Wave.nat O η 96).mul ((ha.pow 4).mul (hp.pow 2))).neg).add ((Wave.nat O η 192).mul ((ha.pow 4).mul hp))).add ((((Wave.nat O η 48).mul ((ha.pow 4).mul hf)).neg).add (((Wave.nat O η 24).mul ((ha.pow 4).mul hj)).neg))).add ((((((Wave.nat O η 30).mul ((ha.pow 2).mul hw)).mul ((ht.pow 2).mul (hp.mul hs))).neg).add ((((Wave.nat O η 84).mul (ha.pow 2)).mul (hw.mul ((ht.pow 2).mul hs))).neg)).add (((((Wave.nat O η 240).mul ((ha.pow 2).mul hw)).mul (ht.mul (hp.mul hz))).neg).add (((Wave.nat O η 48).mul ((ha.pow 2).mul hw)).mul (ht.mul (hp.mul hz1)))))).add (((((((Wave.nat O η 108).mul ((ha.pow 2).mul hw)).mul (ht.mul (hf.mul hz))).neg).add ((((Wave.nat O η 72).mul (ha.pow 2)).mul (hw.mul (ht.mul hz1))).neg)).add ((((Wave.nat O η 156).mul (ha.pow 2)).mul (hw.mul (ht.mul hz2))).add (((Wave.nat O η 24).mul (ha.pow 2)).mul (hw.mul (ht.mul hz3))))).add (((((Wave.nat O η 24).mul (ha.pow 2)).mul ((ht.pow 2).mul (hp.mul hz))).add (((Wave.nat O η 48).mul (ha.pow 2)).mul ((ht.pow 2).mul hz))).add ((((Wave.nat O η 12).mul (ha.pow 2)).mul ((ht.pow 2).mul hz1)).add ((((Wave.nat O η 6).mul (ha.pow 2)).mul ((ht.pow 2).mul hz2)).neg))))) using 1 <;> push_cast <;> ring

end QSR.Integration.Ord.AxisField.Lower.RawAP
