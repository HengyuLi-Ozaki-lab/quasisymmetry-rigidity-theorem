import DataC2h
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

theorem nextC2h (co : ConstantsIn O) (g : Tangent69 h O η)
    (hp : Pair74 h O η 1 p (t-p^2-2*p))
    (ht : Pair74 h O η 1 t (dt2h p t m e))
    (hm : Pair74 h O η 1 m ((2-p-m)*m+2*p*e)) (he : Pair74 h O η 1 e (e*(2-m)))
    (a : C2h p t=0) : Cd2h p t m e=0 := by
  have num := num2g (h:=h) (η:=η) co
  have r := ((((((num 8).times hp).times (hp.times (hp.times hp))).add ((negPair74 (((num 6).times hp).times (hp.times (hp.times ht)))).add (((num 16).times hp).times (hp.times hp)))).add ((((num 3).times hp).times (hp.times (ht.times ht))).add ((negPair74 (((num 24).times hp).times (hp.times ht))).add (negPair74 ((num 96).times (hp.times hp)))))).add (((negPair74 (((num 2).times hp).times (ht.times ht))).add (((num 120).times (hp.times ht)).add (negPair74 ((num 320).times hp)))).add (((((num 3).times ht).times (ht.times ht)).add (negPair74 ((num 52).times (ht.times ht)))).add (((num 288).times ht).add (negPair74 (num 256))))))
  simp only [Nat.cast_one,Nat.cast_ofNat] at r
  unfold C2h at a
  have z := r.zero g (by linear_combination a)
  unfold dt2h at z
  unfold Cd2h
  linear_combination z

theorem nextCd2h (co : ConstantsIn O) (g : Tangent69 h O η)
    (hp : Pair74 h O η 1 p (t-p^2-2*p))
    (ht : Pair74 h O η 1 t (dt2h p t m e))
    (hm : Pair74 h O η 1 m ((2-p-m)*m+2*p*e)) (he : Pair74 h O η 1 e (e*(2-m)))
    (a : Cd2h p t m e=0) : Cdd2h p t m e=0 := by
  have num := num2g (h:=h) (η:=η) co
  have r := ((((((negPair74 (((num 32).times (hp.times hp)).times (hp.times (hp.times hp)))).add (((num 30).times (hp.times hp)).times (hp.times (hp.times ht)))).add ((negPair74 (((num 12).times (hp.times hp)).times (hp.times (hp.times hm)))).add ((((num 24).times (hp.times hp)).times (hp.times (hp.times he))).add (negPair74 (((num 112).times hp).times (hp.times (hp.times hp))))))).add (((negPair74 (((num 18).times (hp.times hp)).times (hp.times (ht.times ht)))).add (((num 24).times (hp.times hp)).times (hp.times (ht.times hm)))).add ((negPair74 (((num 36).times (hp.times hp)).times (hp.times (ht.times he)))).add ((((num 164).times hp).times (hp.times (hp.times ht))).add (negPair74 (((num 72).times hp).times (hp.times (hp.times hm)))))))).add ((((((num 144).times hp).times (hp.times (hp.times he))).add (((num 96).times hp).times (hp.times hp))).add ((negPair74 (((num 12).times (hp.times hp)).times (ht.times (ht.times hm)))).add ((((num 12).times (hp.times hp)).times (ht.times (ht.times he))).add (negPair74 (((num 20).times hp).times (hp.times (ht.times ht))))))).add (((((num 64).times hp).times (hp.times (ht.times hm))).add ((negPair74 (((num 80).times hp).times (hp.times (ht.times he)))).add (negPair74 (((num 216).times hp).times (hp.times ht))))).add ((((num 144).times hp).times (hp.times hm)).add ((negPair74 (((num 288).times hp).times (hp.times he))).add ((num 704).times (hp.times hp))))))).add (((((negPair74 (((num 12).times hp).times (ht.times (ht.times ht)))).add (((num 26).times hp).times (ht.times (ht.times hm)))).add ((negPair74 (((num 44).times hp).times (ht.times (ht.times he)))).add ((((num 164).times hp).times (ht.times ht)).add (negPair74 (((num 464).times hp).times (ht.times hm)))))).add (((((num 688).times hp).times (ht.times he)).add (negPair74 ((num 1008).times (hp.times ht)))).add (((num 1056).times (hp.times hm)).add ((negPair74 ((num 2112).times (hp.times he))).add ((num 640).times hp))))).add ((((negPair74 (((num 18).times ht).times (ht.times (ht.times hm)))).add (((num 18).times ht).times (ht.times (ht.times he)))).add ((negPair74 (((num 2).times ht).times (ht.times ht))).add ((((num 244).times ht).times (ht.times hm)).add (negPair74 (((num 280).times ht).times (ht.times he)))))).add ((((num 120).times (ht.times ht)).add ((negPair74 ((num 992).times (ht.times hm))).add ((num 1408).times (ht.times he)))).add ((negPair74 ((num 320).times ht)).add (((num 1152).times hm).add (negPair74 ((num 2304).times he))))))))
  simp only [Nat.cast_one,Nat.cast_ofNat] at r
  unfold Cd2h at a
  have z := r.zero g (by linear_combination a)
  unfold dt2h at z
  unfold Cdd2h
  linear_combination z


end QSR.Integration.Ord.AxisField.Lower
