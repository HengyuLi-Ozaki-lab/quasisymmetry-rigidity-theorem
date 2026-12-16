import NearAO
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OrderAO
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {r : K}
theorem coeffH {vZ vn va vb vlam vw vt vr5 vr6 vr7 vr8 vs up uf uj uz uz1 uz2 uz3 : K}
    (ha : Near O r va va)
    (hb : Near O r vb vb)
    (hlam : Near O r vlam vlam)
    (hw : Near O r vw vw)
    (ht : Near O r vt vt)
    (hr5 : Near O r vr5 vr5)
    (hr6 : Near O r vr6 vr6)
    (hr7 : Near O r vr7 vr7)
    (hr8 : Near O r vr8 vr8)
    (hp : Near O r up (-2))
    (hf : Near O r uf 8)
    (hj : Near O r uj (-48))
    (hs : Near O r vs vs)
    (hz : Near O r uz vZ)
    (hz1 : Near O r uz1 (vZ*(vn+2)))
    (hz2 : Near O r uz2 (4*vn*vZ))
    (hz3 : Near O r uz3 0)
    : Near O r (coefficientH2j va vb vlam vw vt vr5 vr6 vr7 vr8 up uf uj vs uz uz1 uz2 uz3)
      (coefficientH2j va vb vlam vw vt vr5 vr6 vr7 vr8 (-2) (8) (-48) vs (vZ) (vZ*(vn + 2)) (4*vn*vZ) (0)) := by
  unfold coefficientH2j
  convert (((((((Near.nat O r 96).mul ((ha.pow 4).mul (hp.pow 2))).neg).add ((Near.nat O r 192).mul ((ha.pow 4).mul hp))).add ((((Near.nat O r 48).mul ((ha.pow 4).mul hf)).neg).add (((Near.nat O r 24).mul ((ha.pow 4).mul hj)).neg))).add ((((((Near.nat O r 30).mul ((ha.pow 2).mul hw)).mul ((ht.pow 2).mul (hp.mul hs))).neg).add ((((Near.nat O r 84).mul (ha.pow 2)).mul (hw.mul ((ht.pow 2).mul hs))).neg)).add (((((Near.nat O r 240).mul ((ha.pow 2).mul hw)).mul (ht.mul (hp.mul hz))).neg).add (((Near.nat O r 48).mul ((ha.pow 2).mul hw)).mul (ht.mul (hp.mul hz1)))))).add (((((((Near.nat O r 108).mul ((ha.pow 2).mul hw)).mul (ht.mul (hf.mul hz))).neg).add ((((Near.nat O r 72).mul (ha.pow 2)).mul (hw.mul (ht.mul hz1))).neg)).add ((((Near.nat O r 156).mul (ha.pow 2)).mul (hw.mul (ht.mul hz2))).add (((Near.nat O r 24).mul (ha.pow 2)).mul (hw.mul (ht.mul hz3))))).add (((((Near.nat O r 24).mul (ha.pow 2)).mul ((ht.pow 2).mul (hp.mul hz))).add (((Near.nat O r 48).mul (ha.pow 2)).mul ((ht.pow 2).mul hz))).add ((((Near.nat O r 12).mul (ha.pow 2)).mul ((ht.pow 2).mul hz1)).add ((((Near.nat O r 6).mul (ha.pow 2)).mul ((ht.pow 2).mul hz2)).neg))))) using 1 <;> push_cast <;> ring
end QSR.Integration.Ord.AxisField.Lower.OrderAO
