import WaveAU
import LinPAP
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
noncomputable def curvedP (a b lam w t r5 r6 r7 r8 s z n dp df dj dz dz1 dz2 dz3 cp cf cj cz cz1 cz2 cz3 : F) :=
  -4*a^2*cf*s + 32*a^2*cp*s + 10*cp*s*t*w*z + 8*cz*n*t*z - 16*cz*s*t*w - 16*cz*t*z + 8*cz1*n*t*z + 18*cz1*s*t*w + 8*cz1*t*z - 4*cz2*s*t*w + 4*cz2*t*z + 10*dp*dz*s*t*w - 8*dz*dz1*t + 4*dz*dz2*t + 4*dz1^2*t

theorem forceP {vZ vn va vb vlam vw vt vr5 vr6 vr7 vr8 up uf uj vs uz uz1 uz2 uz3 Dp Df Dj Dz Dz1 Dz2 Dz3 : K}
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
    : Wave2 O η (coefficientP2j va vb vlam vw vt vr5 vr6 vr7 vr8 up uf uj vs uz uz1 uz2 uz3)
      (coefficientP2j va vb vlam vw vt vr5 vr6 vr7 vr8 (-2) 8 (-48) vs vZ (vZ*(vn+2)) (4*vn*vZ) 0)
      (RawAP.slopeP va vb vlam vw vt vr5 vr6 vr7 vr8 vs vZ vn Dp Df Dj Dz Dz1 Dz2 Dz3)
      (coefficientP2j a b lam w t r5 r6 r7 r8 (-2) 8 (-48) s z (z*(n+2)) (4*n*z) 0)
      (RawAP.slopeP a b lam w t r5 r6 r7 r8 s z n dp df dj dz dz1 dz2 dz3)
      (curvedP a b lam w t r5 r6 r7 r8 s z n dp df dj dz dz1 dz2 dz3 cp cf cj cz cz1 cz2 cz3) := by
  unfold coefficientP2j RawAP.slopeP curvedP
  convert ((((((Wave2.nat O η 12).mul (ha.pow2)).mul (hw.mul (ht.pow2))).add (((Wave2.nat O η 32).mul (ha.pow2)).mul (hp.mul hs))).add (((((Wave2.nat O η 4).mul (ha.pow2)).mul (hf.mul hs)).neg).add ((((Wave2.nat O η 32).mul ((ha.pow2).mul hs)).neg).add (((Wave2.nat O η 10).mul (hw.mul ht)).mul (hp.mul (hs.mul hz)))))).add (((((Wave2.nat O η 4).mul hw).mul (ht.mul (hs.mul hz))).add ((((Wave2.nat O η 18).mul hw).mul (ht.mul (hs.mul hz1))).add ((((Wave2.nat O η 4).mul hw).mul (ht.mul (hs.mul hz2))).neg))).add (((((Wave2.nat O η 8).mul ht).mul (hz.mul hz1)).neg).add ((((Wave2.nat O η 4).mul ht).mul (hz.mul hz2)).add ((Wave2.nat O η 4).mul (ht.mul (hz1.pow2))))))) using 1 <;> push_cast <;> ring

end QSR.Integration.Ord.AxisField.Lower.RawAU
