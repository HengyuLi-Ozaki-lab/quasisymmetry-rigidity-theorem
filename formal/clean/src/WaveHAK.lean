import WaveAK
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.MixedAK
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH
variable {a b r z x y N : K} {A U C L₀ J H R₀ : ResidueField O}


open Wave
variable {F : Type} [_root_.Field F]
noncomputable def slopeH (a b lam w t r5 r6 r7 r8 s z n : F) :=
  1728*a^4*n - 12*a^2*n^2*t^2*z - 408*a^2*n^2*t*w*z + 180*a^2*n*s*t^2*w - 168*a^2*n*t^2*z - 1440*a^2*n*t*w*z

theorem waveH {vZ vn va vb vlam vw vt vr5 vr6 vr7 vr8 vs up uf uj uz uz1 uz2 uz3 : K} {a b lam w t r5 r6 r7 r8 s z : ResidueField O}
    (ha : Wave O r va va a (0))
    (hb : Wave O r vb vb b (0))
    (hlam : Wave O r vlam vlam lam (0))
    (hw : Wave O r vw vw w (0))
    (ht : Wave O r vt vt t (0))
    (hr5 : Wave O r vr5 vr5 r5 (0))
    (hr6 : Wave O r vr6 vr6 r6 (0))
    (hr7 : Wave O r vr7 vr7 r7 (0))
    (hr8 : Wave O r vr8 vr8 r8 (0))
    (hp : Wave O r up (-2) (-2) (-6*n))
    (hf : Wave O r uf (8) (8) (36*n))
    (hj : Wave O r uj (-48) (-48) (-288*n))
    (hs : Wave O r vs vs s (0))
    (hz : Wave O r uz (vZ) (z) (-n*z))
    (hz1 : Wave O r uz1 (vZ*(vn + 2)) (z*(n + 2)) (-n*z*(n - 4)))
    (hz2 : Wave O r uz2 (4*vn*vZ) (4*n*z) (12*n*z))
    (hz3 : Wave O r uz3 (0) (0) (-12*n^2*z))
    : Wave O r (coefficientH2j va vb vlam vw vt vr5 vr6 vr7 vr8 up uf uj vs uz uz1 uz2 uz3)
      (coefficientH2j va vb vlam vw vt vr5 vr6 vr7 vr8 (-2) (8) (-48) vs (vZ) (vZ*(vn + 2)) (4*vn*vZ) (0))
      (coefficientH2j a b lam w t r5 r6 r7 r8 (-2) (8) (-48) s (z) (z*(n + 2)) (4*n*z) (0))
      (slopeH a b lam w t r5 r6 r7 r8 s z n) := by
  unfold coefficientH2j slopeH
  convert (((((((Wave.nat O r 96).mul ((ha.pow 4).mul (hp.pow 2))).neg).add ((Wave.nat O r 192).mul ((ha.pow 4).mul hp))).add ((((Wave.nat O r 48).mul ((ha.pow 4).mul hf)).neg).add (((Wave.nat O r 24).mul ((ha.pow 4).mul hj)).neg))).add ((((((Wave.nat O r 30).mul ((ha.pow 2).mul hw)).mul ((ht.pow 2).mul (hp.mul hs))).neg).add ((((Wave.nat O r 84).mul (ha.pow 2)).mul (hw.mul ((ht.pow 2).mul hs))).neg)).add (((((Wave.nat O r 240).mul ((ha.pow 2).mul hw)).mul (ht.mul (hp.mul hz))).neg).add (((Wave.nat O r 48).mul ((ha.pow 2).mul hw)).mul (ht.mul (hp.mul hz1)))))).add (((((((Wave.nat O r 108).mul ((ha.pow 2).mul hw)).mul (ht.mul (hf.mul hz))).neg).add ((((Wave.nat O r 72).mul (ha.pow 2)).mul (hw.mul (ht.mul hz1))).neg)).add ((((Wave.nat O r 156).mul (ha.pow 2)).mul (hw.mul (ht.mul hz2))).add (((Wave.nat O r 24).mul (ha.pow 2)).mul (hw.mul (ht.mul hz3))))).add (((((Wave.nat O r 24).mul (ha.pow 2)).mul ((ht.pow 2).mul (hp.mul hz))).add (((Wave.nat O r 48).mul (ha.pow 2)).mul ((ht.pow 2).mul hz))).add ((((Wave.nat O r 12).mul (ha.pow 2)).mul ((ht.pow 2).mul hz1)).add ((((Wave.nat O r 6).mul (ha.pow 2)).mul ((ht.pow 2).mul hz2)).neg))))) using 1 <;> push_cast <;> ring
end QSR.Integration.Ord.AxisField.Lower.MixedAK
