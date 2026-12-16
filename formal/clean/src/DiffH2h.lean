import DataH2h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m₀ : Mark Ω B Ψ}
variable {h : Ready u m₀} {O : ValuationSubring K} {η : K}
variable {p m t e : ResidueField O}

theorem nextH2h (co : ConstantsIn O) (g : Tangent69 h O η)
    (hp : Pair74 h O η 1 p (t-p^2-2*p))
    (ht : Pair74 h O η 1 t (dt2h p t m e))
    (hm : Pair74 h O η 1 m ((2-p-m)*m+2*p*e)) (he : Pair74 h O η 1 e (e*(2-m)))
    (a : H2h p t=0) : Hd2h p t m e=0 := by
  have num := num2g (h:=h) (η:=η) co
  have r := (((((negPair74 (((num 4).times (hp.times hp)).times (hp.times (hp.times ht)))).add (((num 48).times hp).times (hp.times (hp.times hp)))).add ((((num 4).times hp).times (hp.times (hp.times ht))).add (negPair74 (((num 48).times hp).times (hp.times hp))))).add (((negPair74 (((num 1).times (hp.times hp)).times (ht.times (ht.times ht)))).add (((num 120).times hp).times (hp.times ht))).add ((negPair74 ((num 576).times (hp.times hp))).add (((num 11).times hp).times (ht.times (ht.times ht)))))).add ((((negPair74 (((num 228).times hp).times (ht.times ht))).add ((num 1168).times (hp.times ht))).add ((negPair74 ((num 192).times hp)).add (negPair74 (((num 1).times ht).times (ht.times (ht.times ht)))))).add (((((num 24).times ht).times (ht.times ht)).add (negPair74 ((num 96).times (ht.times ht)))).add ((negPair74 ((num 640).times ht)).add (num 768)))))
  simp only [Nat.cast_one,Nat.cast_ofNat] at r
  unfold H2h at a
  have z := r.zero g (by linear_combination a)
  unfold dt2h at z
  unfold Hd2h
  linear_combination z

theorem nextHd2h (co : ConstantsIn O) (g : Tangent69 h O η)
    (hp : Pair74 h O η 1 p (t-p^2-2*p))
    (ht : Pair74 h O η 1 t (dt2h p t m e))
    (hm : Pair74 h O η 1 m ((2-p-m)*m+2*p*e)) (he : Pair74 h O η 1 e (e*(2-m)))
    (a : Hd2h p t m e=0) : Hdd2h p t m e=0 := by
  have num := num2g (h:=h) (η:=η) co
  have r := ((((((((num 24).times (hp.times hp)).times ((hp.times hp).times (hp.times ht))).add ((negPair74 (((num 8).times (hp.times hp)).times ((hp.times hp).times (hp.times hm)))).add (((num 16).times (hp.times hp)).times ((hp.times hp).times (hp.times he))))).add (((negPair74 (((num 192).times (hp.times hp)).times (hp.times (hp.times hp)))).add (((num 8).times (hp.times hp)).times ((hp.times hp).times (ht.times hm)))).add ((negPair74 (((num 8).times (hp.times hp)).times ((hp.times hp).times (ht.times he)))).add (((num 12).times (hp.times hp)).times (hp.times (hp.times ht)))))).add (((negPair74 (((num 8).times (hp.times hp)).times (hp.times (hp.times hm)))).add ((((num 16).times (hp.times hp)).times (hp.times (hp.times he))).add (negPair74 (((num 240).times hp).times (hp.times (hp.times hp)))))).add (((((num 8).times (hp.times hp)).times ((hp.times ht).times (ht.times ht))).add (negPair74 (((num 6).times (hp.times hp)).times ((hp.times ht).times (ht.times hm))))).add ((((num 12).times (hp.times hp)).times ((hp.times ht).times (ht.times he))).add (negPair74 (((num 16).times (hp.times hp)).times (hp.times (ht.times ht)))))))).add ((((negPair74 (((num 8).times (hp.times hp)).times (hp.times (ht.times hm)))).add ((((num 8).times (hp.times hp)).times (hp.times (ht.times he))).add (negPair74 (((num 312).times hp).times (hp.times (hp.times ht)))))).add (((((num 256).times hp).times (hp.times (hp.times hm))).add (negPair74 (((num 512).times hp).times (hp.times (hp.times he))))).add ((((num 1440).times hp).times (hp.times hp)).add (((num 6).times (hp.times hp)).times ((ht.times ht).times (ht.times hm)))))).add ((((negPair74 (((num 6).times (hp.times hp)).times ((ht.times ht).times (ht.times he)))).add (negPair74 (((num 73).times (hp.times hp)).times (ht.times (ht.times ht))))).add ((((num 54).times (hp.times hp)).times (ht.times (ht.times hm))).add (negPair74 (((num 108).times (hp.times hp)).times (ht.times (ht.times he)))))).add (((((num 1152).times hp).times (hp.times (ht.times ht))).add (negPair74 (((num 1152).times hp).times (hp.times (ht.times hm))))).add ((((num 2064).times hp).times (hp.times (ht.times he))).add (negPair74 (((num 4128).times hp).times (hp.times ht)))))))).add (((((((num 2816).times hp).times (hp.times hm)).add ((negPair74 (((num 5632).times hp).times (hp.times he))).add ((num 2496).times (hp.times hp)))).add (((((num 6).times (hp.times ht)).times (ht.times (ht.times ht))).add (negPair74 (((num 74).times (hp.times ht)).times (ht.times (ht.times hm))))).add ((((num 82).times (hp.times ht)).times (ht.times (ht.times he))).add (negPair74 (((num 166).times hp).times (ht.times (ht.times ht))))))).add ((((((num 1188).times hp).times (ht.times (ht.times hm))).add (negPair74 (((num 1464).times hp).times (ht.times (ht.times he))))).add ((((num 1080).times hp).times (ht.times ht)).add (negPair74 (((num 4544).times hp).times (ht.times hm))))).add (((((num 6752).times hp).times (ht.times he)).add (negPair74 ((num 2208).times (hp.times ht)))).add (((num 3392).times (hp.times hm)).add (negPair74 ((num 6784).times (hp.times he))))))).add (((((num 384).times hp).add ((((num 8).times (ht.times ht)).times (ht.times (ht.times hm))).add (negPair74 (((num 8).times (ht.times ht)).times (ht.times (ht.times he)))))).add (((((num 11).times ht).times (ht.times (ht.times ht))).add (negPair74 (((num 160).times ht).times (ht.times (ht.times hm))))).add ((((num 176).times ht).times (ht.times (ht.times he))).add (negPair74 (((num 228).times ht).times (ht.times ht)))))).add ((((((num 672).times ht).times (ht.times hm)).add (negPair74 (((num 960).times ht).times (ht.times he)))).add (((num 1168).times (ht.times ht)).add ((num 512).times (ht.times hm)))).add ((((num 256).times (ht.times he)).add (negPair74 ((num 192).times ht))).add ((negPair74 ((num 2560).times hm)).add ((num 5120).times he)))))))
  simp only [Nat.cast_one,Nat.cast_ofNat] at r
  unfold Hd2h at a
  have z := r.zero g (by linear_combination a)
  unfold dt2h at z
  unfold Hdd2h
  linear_combination z


end QSR.Integration.Ord.AxisField.Lower
