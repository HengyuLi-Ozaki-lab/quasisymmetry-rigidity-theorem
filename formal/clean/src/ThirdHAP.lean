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

theorem readH {va vb vlam vw vt vr5 vr6 vr7 vr8 vp vf vj vs vz vz1 vz2 vz3 vw1 vw2 vw3 : K} {a b lam w t r5 r6 r7 r8 p f j s z z1 z2 z3 w1 w2 w3 : ResidueField O}
    (ha : Reduces O va a)
    (hb : Reduces O vb b)
    (hlam : Reduces O vlam lam)
    (hw : Reduces O vw w)
    (ht : Reduces O vt t)
    (hr5 : Reduces O vr5 r5)
    (hr6 : Reduces O vr6 r6)
    (hr7 : Reduces O vr7 r7)
    (hr8 : Reduces O vr8 r8)
    (hp : Reduces O vp p)
    (hf : Reduces O vf f)
    (hj : Reduces O vj j)
    (hs : Reduces O vs s)
    (hz : Reduces O vz z)
    (hz1 : Reduces O vz1 z1)
    (hz2 : Reduces O vz2 z2)
    (hz3 : Reduces O vz3 z3)
    (hw1 : Reduces O vw1 w1)
    (hw2 : Reduces O vw2 w2)
    (hw3 : Reduces O vw3 w3)
    : Reduces O (thirdH2l va vb vlam vw vt vr5 vr6 vr7 vr8 vp vf vj vs vz vz1 vz2 vz3 vw1 vw2 vw3) (thirdH2l a b lam w t r5 r6 r7 r8 p f j s z z1 z2 z3 w1 w2 w3) := by
  unfold thirdH2l
  exact ((((((((num O 72).mul ((ha.pow 4).mul hb)).mul (hlam.mul (ht.mul hp))).add ((((num O 720).mul (ha.pow 4)).mul (hw.mul hp)).add (((num O 312).mul (ha.pow 4)).mul (hw.mul hf)))).add ((((num O 1152).mul ((ha.pow 4).mul hw)).neg).add (((((num O 288).mul (ha.pow 4)).mul (ht.mul (hr6.mul hp))).neg).add (((num O 160).mul (ha.pow 4)).mul (ht.mul hp))))).add (((((num O 240).mul ((ha.pow 4).mul ht)).neg).add ((((num O 6).mul ((ha.pow 3).mul (hb.pow 2))).mul (hlam.mul ((ht.pow 2).mul hs))).add (((num O 12).mul ((ha.pow 3).mul hb)).mul ((ht.pow 2).mul (hr6.mul hs))))).add (((((num O 48).mul (ha.pow 3)).mul (hb.mul ((ht.pow 2).mul hs))).neg).add ((((num O 144).mul ((ha.pow 3).mul hb)).mul (ht.mul (hr8.mul hp))).add (((num O 48).mul ((ha.pow 3).mul hb)).mul (ht.mul (hp.mul hz))))))).add ((((((num O 48).mul (ha.pow 3)).mul (hb.mul (ht.mul hz))).add (((((num O 48).mul (ha.pow 3)).mul (hb.mul (ht.mul hz1))).neg).add ((((num O 96).mul (ha.pow 3)).mul (hlam.mul (hw.mul (ht.pow 2)))).neg))).add ((((num O 216).mul ((ha.pow 3).mul hw)).mul (ht.mul (hr7.mul hp))).add ((((num O 36).mul (ha.pow 3)).mul ((ht.pow 2).mul hr7)).add ((((num O 24).mul ((ha.pow 2).mul (hb.pow 2))).mul ((ht.pow 2).mul (hr8.mul hs))).neg)))).add (((((num O 6).mul ((ha.pow 2).mul hb)).mul ((hlam.mul (hw.pow 2)).mul ((ht.pow 2).mul hs))).add (((((num O 36).mul ((ha.pow 2).mul hb)).mul ((hw.mul (ht.pow 2)).mul (hr7.mul hs))).neg).add (((num O 18).mul ((ha.pow 2).mul (hlam.pow 2))).mul ((hw.mul ht).mul (hp.mul hs))))).add ((((((num O 24).mul ((ha.pow 2).mul (hw.pow 2))).mul ((ht.pow 2).mul (hr6.mul hs))).neg).add (((num O 72).mul (ha.pow 2)).mul ((hw.pow 2).mul ((ht.pow 2).mul hs)))).add ((((num O 600).mul ((ha.pow 2).mul (hw.pow 2))).mul (ht.mul (hp.mul hz))).add (((num O 240).mul (ha.pow 2)).mul ((hw.pow 2).mul (ht.mul hz)))))))).add (((((((num O 168).mul (ha.pow 2)).mul ((hw.pow 2).mul (ht.mul hz1))).add (((((num O 216).mul (ha.pow 2)).mul ((hw.pow 2).mul (ht.mul hz2))).neg).add ((((num O 72).mul (ha.pow 2)).mul (hw.mul ((ht.pow 2).mul hz))).neg))).add (((((num O 12).mul (ha.pow 2)).mul (hw.mul ((ht.pow 2).mul hz1))).neg).add (((((num O 72).mul (ha.pow 2)).mul ((ht.pow 2).mul (hs.mul hw1))).neg).add (((num O 12).mul (ha.pow 2)).mul ((ht.pow 2).mul (hs.mul hw2)))))).add ((((((num O 192).mul ((ha.pow 2).mul ht)).mul (hp.mul (hz.mul hw1))).neg).add (((((num O 96).mul (ha.pow 2)).mul (ht.mul (hz.mul hw2))).neg).add ((((num O 48).mul (ha.pow 2)).mul (ht.mul (hz.mul hw3))).neg))).add ((((num O 96).mul (ha.pow 2)).mul (ht.mul (hz1.mul hw1))).add (((((num O 48).mul (ha.pow 2)).mul (ht.mul (hz1.mul hw2))).neg).add (((num O 48).mul (ha.pow 2)).mul (ht.mul (hz2.mul hw1))))))).add ((((((num O 544).mul (ha.pow 2)).mul (hp.mul (hs.mul hz))).add (((((num O 280).mul (ha.pow 2)).mul (hp.mul (hs.mul hz1))).neg).add ((((num O 164).mul (ha.pow 2)).mul (hf.mul (hs.mul hz))).neg))).add (((((num O 864).mul (ha.pow 2)).mul (hs.mul hz)).neg).add ((((num O 616).mul (ha.pow 2)).mul (hs.mul hz1)).add ((((num O 164).mul (ha.pow 2)).mul (hs.mul hz2)).neg)))).add (((((num O 12).mul (ha.mul hb)).mul (((hw.pow 2).mul (ht.pow 2)).mul (hr8.mul hs))).add ((((((num O 96).mul ha).mul (hlam.mul hw)).mul ((ht.mul hp).mul (hs.mul hz))).neg).add ((((num O 96).mul (ha.mul hlam)).mul ((hw.mul ht).mul (hs.mul hz1))).neg))).add (((((num O 36).mul (ha.mul ht)).mul ((hr7.mul hp).mul (hs.mul hz))).add (((num O 36).mul (ha.mul ht)).mul (hr7.mul (hs.mul hz1)))).add ((((num O 78).mul (hw.mul ht)).mul (hp.mul (hs.mul (hz.pow 2)))).add (((num O 156).mul (hw.mul ht)).mul (hs.mul (hz.mul hz1)))))))))

end QSR.Integration.Ord.AxisField.Lower.RawAP
