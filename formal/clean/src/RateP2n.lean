import DataP2n
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 200000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
  {h : Ready u m} {O : ValuationSubring K} {η : K}
  {p A t w d j v L R Z : ResidueField O}

theorem rateP2n_spec (co : ConstantsIn O)
    (hp : Pair74 h O η 1 p (-p*(p+2)))
    (hA : Pair74 h O η 1 A (2*(p-2)*A)) (ht : Pair74 h O η 1 t (t*(2-p)))
    (hw : Pair74 h O η 1 w 0) (hd : Pair74 h O η 1 d 0) (hj : Pair74 h O η 1 j 0)
    (hv : Pair74 h O η 1 v 0) (hL : Pair74 h O η 1 L 0)
    (hR : Pair74 h O η 1 R ((p-2)*R)) (hZ : Pair74 h O η 1 Z 0) :
    Pair74 h O η 1 (numP2n p A t w d j v L R Z) (rateP2n p A t w d j v L R Z) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have z := ((((((negPair74 (((hp.times (hp.times hp)).times ((hp.times hp).times (hA.times hA))).num 256)).add ((((hp.times (hp.times hp)).times (hp.times (hA.times hA))).num 1024).add (((hp.times (hp.times hp)).times (hp.times (hA.times hw))).num 640))).add (((negPair74 (((hp.times (hp.times hp)).times (hp.times (hA.times hd))).num 256)).add (((hp.times (hp.times hp)).times (hp.times (hA.times hj))).num 256)).add ((((hp.times hp).times (hp.times (hA.times hA))).num 6144).add (negPair74 (((hp.times hp).times (hp.times (hA.times ht))).num 160))))).add (((((hp.times hp).times (hp.times (hA.times hw))).num 1280).add ((negPair74 (((hp.times hp).times (hp.times (hw.times hw))).num 960)).add (((hp.times hp).times (hp.times (hw.times hd))).num 512))).add (((negPair74 (((hp.times hp).times (hp.times (hw.times hj))).num 1024)).add (negPair74 (((hp.times hp).times (hp.times (hd.times hd))).num 64))).add ((((hp.times hp).times (hp.times (hd.times hj))).num 256).add (negPair74 (((hp.times hp).times (hp.times (hj.times hj))).num 256)))))).add ((((negPair74 (((hp.times hp).times (hA.times hA)).num 8192)).add ((((hp.times hp).times (hA.times ht)).num 1088).add (((hp.times hp).times (hA.times hw)).num 6400))).add (((negPair74 (((hp.times hp).times (hA.times hd)).num 768)).add (((hp.times hp).times (hA.times hj)).num 5120)).add ((negPair74 (((hp.times hp).times (ht.times hw)).num 32)).add (negPair74 (((hp.times hp).times (hw.times hw)).num 5696))))).add ((((((hp.times hp).times (hw.times hd)).num 2560).add (negPair74 (((hp.times hp).times (hw.times hj)).num 3456))).add ((negPair74 (((hp.times hp).times (hd.times hd)).num 256)).add (((hp.times hp).times (hd.times hj)).num 768))).add (((negPair74 (((hp.times hp).times (hj.times hj)).num 512)).add ((hp.times (hp.times hv)).num 320)).add (((hp.times (hp.times hL)).num 64).add ((hp.times (hp.times hR)).num 128)))))).add (((((negPair74 ((hp.times (hA.times hA)).num 53248)).add (((hp.times (hA.times ht)).num 2560).add ((hp.times (hA.times hw)).num 30720))).add (((negPair74 ((hp.times (hA.times hd)).num 7168)).add ((hp.times (hA.times hj)).num 12288)).add (((hp.times (ht.times ht)).num 4).add ((hp.times (ht.times hw)).num 1072)))).add (((negPair74 ((hp.times (ht.times hd)).num 128)).add (((hp.times (ht.times hj)).num 256).add (negPair74 ((hp.times (hw.times hw)).num 11904)))).add ((((hp.times (hw.times hd)).num 4416).add (negPair74 ((hp.times (hw.times hj)).num 2816))).add ((negPair74 ((hp.times (hd.times hd)).num 320)).add ((hp.times (hd.times hj)).num 512))))).add (((((hp.times hv).num 640).add (((hp.times hL).num 256).add ((hp.times hR).num 512))).add (((negPair74 ((hA.times hA).num 49152)).add (negPair74 ((hA.times ht).num 512))).add (((hA.times hw).num 35840).add (negPair74 ((hA.times hd).num 7168))))).add ((((negPair74 ((ht.times ht).num 24)).add ((ht.times hw).num 960)).add ((negPair74 ((ht.times hd).num 128)).add (negPair74 ((hw.times hw).num 8704)))).add ((((hw.times hd).num 2688).add (negPair74 ((hd.times hd).num 128))).add ((hL.num 256).add (hR.num 512)))))))
  simp only [Nat.cast_ofNat,Nat.cast_one] at z
  unfold numP2n rateP2n
  convert z using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
