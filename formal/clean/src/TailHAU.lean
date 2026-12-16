import WaveAU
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
noncomputable def linearH (a b lam w t r5 r6 r7 r8 s z n w1 w2 w3 dp df dj dz dz1 dz2 dz3 dw1 dw2 dw3 : F) :=
  72*a^4*b*dp*lam*t + 312*a^4*df*w - 288*a^4*dp*r6*t + 160*a^4*dp*t + 720*a^4*dp*w + 144*a^3*b*dp*r8*t + 48*a^3*b*dp*t*z - 48*a^3*b*dz*t - 48*a^3*b*dz1*t + 216*a^3*dp*r7*t*w - 164*a^2*df*s*z + 18*a^2*dp*lam^2*s*t*w - 280*a^2*dp*n*s*z - 16*a^2*dp*s*z + 600*a^2*dp*t*w^2*z - 192*a^2*dp*t*w1*z + 288*a^2*dw1*n*t*z - 72*a^2*dw1*s*t^2 + 576*a^2*dw1*t*z - 48*a^2*dw2*n*t*z + 12*a^2*dw2*s*t^2 - 192*a^2*dw2*t*z - 48*a^2*dw3*t*z - 3264*a^2*dz*s - 72*a^2*dz*t^2*w - 960*a^2*dz*t*w^2 + 384*a^2*dz*t*w1 - 96*a^2*dz*t*w2 - 48*a^2*dz*t*w3 + 1176*a^2*dz1*s - 12*a^2*dz1*t^2*w + 168*a^2*dz1*t*w^2 + 96*a^2*dz1*t*w1 - 48*a^2*dz1*t*w2 - 164*a^2*dz2*s - 216*a^2*dz2*t*w^2 + 48*a^2*dz2*t*w1 - 96*a*dp*lam*s*t*w*z + 36*a*dp*r7*s*t*z + 192*a*dz*lam*s*t*w - 72*a*dz*r7*s*t - 96*a*dz1*lam*s*t*w + 36*a*dz1*r7*s*t + 78*dp*s*t*w*z^2 + 156*dz*n*s*t*w*z + 156*dz1*s*t*w*z

theorem tailH {vZ vn va vb vlam vw vt vr5 vr6 vr7 vr8 up uf uj vs uz uz1 uz2 uz3 uw1 uw2 uw3 vw1 vw2 vw3 : K}
    {a b lam w t r5 r6 r7 r8 s z w1 w2 w3 dp df dj dz dz1 dz2 dz3 dw1 dw2 dw3 : ResidueField O}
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
    (hw1 : Wave O η uw1 vw1 w1 dw1)
    (hw2 : Wave O η uw2 vw2 w2 dw2)
    (hw3 : Wave O η uw3 vw3 w3 dw3)
    : Wave O η (thirdH2l va vb vlam vw vt vr5 vr6 vr7 vr8 up uf uj vs uz uz1 uz2 uz3 uw1 uw2 uw3)
      (thirdH2l va vb vlam vw vt vr5 vr6 vr7 vr8 (-2) 8 (-48) vs vZ (vZ*(vn+2)) (4*vn*vZ) 0 vw1 vw2 vw3)
      (thirdH2l a b lam w t r5 r6 r7 r8 (-2) 8 (-48) s z (z*(n+2)) (4*n*z) 0 w1 w2 w3)
      (linearH a b lam w t r5 r6 r7 r8 s z n w1 w2 w3 dp df dj dz dz1 dz2 dz3 dw1 dw2 dw3) := by
  unfold thirdH2l linearH
  convert ((((((((Wave.nat O η 72).mul ((ha.pow 4).mul hb)).mul (hlam.mul (ht.mul hp))).add ((((Wave.nat O η 720).mul (ha.pow 4)).mul (hw.mul hp)).add (((Wave.nat O η 312).mul (ha.pow 4)).mul (hw.mul hf)))).add ((((Wave.nat O η 1152).mul ((ha.pow 4).mul hw)).neg).add (((((Wave.nat O η 288).mul (ha.pow 4)).mul (ht.mul (hr6.mul hp))).neg).add (((Wave.nat O η 160).mul (ha.pow 4)).mul (ht.mul hp))))).add (((((Wave.nat O η 240).mul ((ha.pow 4).mul ht)).neg).add ((((Wave.nat O η 6).mul ((ha.pow 3).mul (hb.pow 2))).mul (hlam.mul ((ht.pow 2).mul hs))).add (((Wave.nat O η 12).mul ((ha.pow 3).mul hb)).mul ((ht.pow 2).mul (hr6.mul hs))))).add (((((Wave.nat O η 48).mul (ha.pow 3)).mul (hb.mul ((ht.pow 2).mul hs))).neg).add ((((Wave.nat O η 144).mul ((ha.pow 3).mul hb)).mul (ht.mul (hr8.mul hp))).add (((Wave.nat O η 48).mul ((ha.pow 3).mul hb)).mul (ht.mul (hp.mul hz))))))).add ((((((Wave.nat O η 48).mul (ha.pow 3)).mul (hb.mul (ht.mul hz))).add (((((Wave.nat O η 48).mul (ha.pow 3)).mul (hb.mul (ht.mul hz1))).neg).add ((((Wave.nat O η 96).mul (ha.pow 3)).mul (hlam.mul (hw.mul (ht.pow 2)))).neg))).add ((((Wave.nat O η 216).mul ((ha.pow 3).mul hw)).mul (ht.mul (hr7.mul hp))).add ((((Wave.nat O η 36).mul (ha.pow 3)).mul ((ht.pow 2).mul hr7)).add ((((Wave.nat O η 24).mul ((ha.pow 2).mul (hb.pow 2))).mul ((ht.pow 2).mul (hr8.mul hs))).neg)))).add (((((Wave.nat O η 6).mul ((ha.pow 2).mul hb)).mul ((hlam.mul (hw.pow 2)).mul ((ht.pow 2).mul hs))).add (((((Wave.nat O η 36).mul ((ha.pow 2).mul hb)).mul ((hw.mul (ht.pow 2)).mul (hr7.mul hs))).neg).add (((Wave.nat O η 18).mul ((ha.pow 2).mul (hlam.pow 2))).mul ((hw.mul ht).mul (hp.mul hs))))).add ((((((Wave.nat O η 24).mul ((ha.pow 2).mul (hw.pow 2))).mul ((ht.pow 2).mul (hr6.mul hs))).neg).add (((Wave.nat O η 72).mul (ha.pow 2)).mul ((hw.pow 2).mul ((ht.pow 2).mul hs)))).add ((((Wave.nat O η 600).mul ((ha.pow 2).mul (hw.pow 2))).mul (ht.mul (hp.mul hz))).add (((Wave.nat O η 240).mul (ha.pow 2)).mul ((hw.pow 2).mul (ht.mul hz)))))))).add (((((((Wave.nat O η 168).mul (ha.pow 2)).mul ((hw.pow 2).mul (ht.mul hz1))).add (((((Wave.nat O η 216).mul (ha.pow 2)).mul ((hw.pow 2).mul (ht.mul hz2))).neg).add ((((Wave.nat O η 72).mul (ha.pow 2)).mul (hw.mul ((ht.pow 2).mul hz))).neg))).add (((((Wave.nat O η 12).mul (ha.pow 2)).mul (hw.mul ((ht.pow 2).mul hz1))).neg).add (((((Wave.nat O η 72).mul (ha.pow 2)).mul ((ht.pow 2).mul (hs.mul hw1))).neg).add (((Wave.nat O η 12).mul (ha.pow 2)).mul ((ht.pow 2).mul (hs.mul hw2)))))).add ((((((Wave.nat O η 192).mul ((ha.pow 2).mul ht)).mul (hp.mul (hz.mul hw1))).neg).add (((((Wave.nat O η 96).mul (ha.pow 2)).mul (ht.mul (hz.mul hw2))).neg).add ((((Wave.nat O η 48).mul (ha.pow 2)).mul (ht.mul (hz.mul hw3))).neg))).add ((((Wave.nat O η 96).mul (ha.pow 2)).mul (ht.mul (hz1.mul hw1))).add (((((Wave.nat O η 48).mul (ha.pow 2)).mul (ht.mul (hz1.mul hw2))).neg).add (((Wave.nat O η 48).mul (ha.pow 2)).mul (ht.mul (hz2.mul hw1))))))).add ((((((Wave.nat O η 544).mul (ha.pow 2)).mul (hp.mul (hs.mul hz))).add (((((Wave.nat O η 280).mul (ha.pow 2)).mul (hp.mul (hs.mul hz1))).neg).add ((((Wave.nat O η 164).mul (ha.pow 2)).mul (hf.mul (hs.mul hz))).neg))).add (((((Wave.nat O η 864).mul (ha.pow 2)).mul (hs.mul hz)).neg).add ((((Wave.nat O η 616).mul (ha.pow 2)).mul (hs.mul hz1)).add ((((Wave.nat O η 164).mul (ha.pow 2)).mul (hs.mul hz2)).neg)))).add (((((Wave.nat O η 12).mul (ha.mul hb)).mul (((hw.pow 2).mul (ht.pow 2)).mul (hr8.mul hs))).add ((((((Wave.nat O η 96).mul ha).mul (hlam.mul hw)).mul ((ht.mul hp).mul (hs.mul hz))).neg).add ((((Wave.nat O η 96).mul (ha.mul hlam)).mul ((hw.mul ht).mul (hs.mul hz1))).neg))).add (((((Wave.nat O η 36).mul (ha.mul ht)).mul ((hr7.mul hp).mul (hs.mul hz))).add (((Wave.nat O η 36).mul (ha.mul ht)).mul (hr7.mul (hs.mul hz1)))).add ((((Wave.nat O η 78).mul (hw.mul ht)).mul (hp.mul (hs.mul (hz.pow 2)))).add (((Wave.nat O η 156).mul (hw.mul ht)).mul (hs.mul (hz.mul hz1))))))))) using 1 <;> push_cast <;> ring

end QSR.Integration.Ord.AxisField.Lower.RawAU
