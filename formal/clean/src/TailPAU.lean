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
noncomputable def linearP (a b lam w t r5 r6 r7 r8 s z n w1 w2 w3 dp df dj dz dz1 dz2 dz3 dw1 dw2 dw3 : F) :=
  -36*a^2*dp*s*w + 8*a^2*dp*z - 8*a^2*dw1*t^2 - 128*a^2*dz + 56*a^2*dz1 - 8*a^2*dz2 + 4*a*b*dz*s*t - 16*dw1*n*s*t*z - 16*dw1*s*t*z - 8*dw2*s*t*z + 20*dz*n*t*w*z - 16*dz*s*t*w^2 + 16*dz*s*t*w1 - 8*dz*s*t*w2 + 48*dz*t*w*z - 20*dz1*s*t*w^2 - 16*dz1*s*t*w1 + 20*dz1*t*w*z

theorem tailP {vZ vn va vb vlam vw vt vr5 vr6 vr7 vr8 up uf uj vs uz uz1 uz2 uz3 uw1 uw2 uw3 vw1 vw2 vw3 : K}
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
    : Wave O η (thirdP2l va vb vlam vw vt vr5 vr6 vr7 vr8 up uf uj vs uz uz1 uz2 uz3 uw1 uw2 uw3)
      (thirdP2l va vb vlam vw vt vr5 vr6 vr7 vr8 (-2) 8 (-48) vs vZ (vZ*(vn+2)) (4*vn*vZ) 0 vw1 vw2 vw3)
      (thirdP2l a b lam w t r5 r6 r7 r8 (-2) 8 (-48) s z (z*(n+2)) (4*n*z) 0 w1 w2 w3)
      (linearP a b lam w t r5 r6 r7 r8 s z n w1 w2 w3 dp df dj dz dz1 dz2 dz3 dw1 dw2 dw3) := by
  unfold thirdP2l linearP
  convert (((((((Wave.nat O η 2).mul (ha.pow 3)).mul ((hb.pow 2).mul (hlam.mul (ht.pow 2)))).add ((((Wave.nat O η 4).mul (ha.pow 3)).mul (hb.mul ((ht.pow 2).mul hr6))).add ((((Wave.nat O η 16).mul (ha.pow 3)).mul (hb.mul (ht.pow 2))).neg))).add ((((((Wave.nat O η 8).mul (ha.pow 2)).mul ((hb.pow 2).mul ((ht.pow 2).mul hr8))).neg).add (((Wave.nat O η 2).mul ((ha.pow 2).mul hb)).mul (hlam.mul ((hw.pow 2).mul (ht.pow 2))))).add ((((Wave.nat O η 4).mul ((ha.pow 2).mul hb)).mul (hlam.mul (ht.mul hs))).add ((((Wave.nat O η 12).mul ((ha.pow 2).mul hb)).mul (hw.mul ((ht.pow 2).mul hr7))).neg)))).add (((((((Wave.nat O η 4).mul (ha.pow 2)).mul ((hlam.pow 2).mul (hw.mul ht))).neg).add ((((Wave.nat O η 8).mul (ha.pow 2)).mul ((hw.pow 2).mul ((ht.pow 2).mul hr6))).neg)).add (((((Wave.nat O η 16).mul (ha.pow 2)).mul ((hw.pow 2).mul (ht.pow 2))).neg).add ((((Wave.nat O η 36).mul (ha.pow 2)).mul (hw.mul (hp.mul hs))).neg))).add (((((Wave.nat O η 96).mul (ha.pow 2)).mul (hw.mul hs)).add ((((Wave.nat O η 8).mul (ha.pow 2)).mul ((ht.pow 2).mul hw1)).neg)).add (((((Wave.nat O η 16).mul (ha.pow 2)).mul (ht.mul (hr6.mul hs))).neg).add (((Wave.nat O η 24).mul (ha.pow 2)).mul (ht.mul hs)))))).add ((((((Wave.nat O η 8).mul (ha.pow 2)).mul (hp.mul hz)).add ((((Wave.nat O η 112).mul ((ha.pow 2).mul hz)).neg).add ((Wave.nat O η 56).mul ((ha.pow 2).mul hz1)))).add (((((Wave.nat O η 8).mul ((ha.pow 2).mul hz2)).neg).add (((Wave.nat O η 4).mul (ha.mul hb)).mul ((hw.pow 2).mul ((ht.pow 2).mul hr8)))).add ((((Wave.nat O η 8).mul (ha.mul hb)).mul (ht.mul (hr8.mul hs))).add (((Wave.nat O η 4).mul (ha.mul hb)).mul (ht.mul (hs.mul hz)))))).add ((((((Wave.nat O η 12).mul (ha.mul hw)).mul (ht.mul (hr7.mul hs))).add ((((Wave.nat O η 16).mul (hw.pow 2)).mul (ht.mul (hs.mul hz))).neg)).add (((((Wave.nat O η 20).mul (hw.pow 2)).mul (ht.mul (hs.mul hz1))).neg).add (((Wave.nat O η 4).mul hw).mul (ht.mul (hz.pow 2))))).add (((((Wave.nat O η 20).mul hw).mul (ht.mul (hz.mul hz1))).add (((Wave.nat O η 16).mul ht).mul (hs.mul (hz.mul hw1)))).add (((((Wave.nat O η 8).mul ht).mul (hs.mul (hz.mul hw2))).neg).add ((((Wave.nat O η 16).mul ht).mul (hs.mul (hz1.mul hw1))).neg)))))) using 1 <;> push_cast <;> ring

end QSR.Integration.Ord.AxisField.Lower.RawAU
