import Velocity2h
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

theorem nextobs2h (co : ConstantsIn O) (g : Tangent69 h O η)
    (hp : Pair74 h O η 1 p (t-p^2-2*p))
    (ht : Pair74 h O η 1 t (dt2h p t m e))
    (hm : Pair74 h O η 1 m ((2-p-m)*m+2*p*e)) (he : Pair74 h O η 1 e (e*(2-m)))
    (a : obs2h p t m e=0) : first2h p t m e=0 := by
  have num := num2g (h:=h) (η:=η) co
  have r := (((((negPair74 (((num 1).times hp).times (hp.times hp))).add (((num 2).times hp).times (hp.times hm))).add ((negPair74 (((num 2).times hp).times (hp.times he))).add ((negPair74 (((num 1).times hp).times (ht.times he))).add (negPair74 ((num 5).times (hp.times ht)))))).add (((negPair74 (((num 1).times hp).times (hm.times hm))).add (((num 2).times hp).times (hm.times he))).add ((negPair74 ((num 10).times (hp.times hm))).add (((num 16).times (hp.times he)).add ((num 12).times hp))))).add (((((num 1).times (ht.times ht)).add (((num 1).times ht).times (hm.times hm))).add ((negPair74 (((num 1).times ht).times (hm.times he))).add (((num 2).times (ht.times hm)).add (negPair74 ((num 16).times ht))))).add (((negPair74 ((num 2).times (hm.times hm))).add ((num 4).times (hm.times he))).add (((num 8).times hm).add ((negPair74 ((num 32).times he)).add (num 16))))))
  simp only [Nat.cast_one,Nat.cast_ofNat] at r
  unfold obs2h at a
  have z := r.zero g (by linear_combination a)
  unfold dt2h at z
  unfold first2h
  linear_combination z-2*(e-2*m)*a

theorem nextfirst2h (co : ConstantsIn O) (g : Tangent69 h O η)
    (hp : Pair74 h O η 1 p (t-p^2-2*p))
    (ht : Pair74 h O η 1 t (dt2h p t m e))
    (hm : Pair74 h O η 1 m ((2-p-m)*m+2*p*e)) (he : Pair74 h O η 1 e (e*(2-m)))
    (a : first2h p t m e=0) : second2h p t m e=0 := by
  have num := num2g (h:=h) (η:=η) co
  have r := ((((((((num 3).times hp).times (hp.times (hp.times hp))).add (negPair74 (((num 10).times hp).times (hp.times (hp.times hm))))).add ((((num 10).times hp).times (hp.times (hp.times he))).add (((num 6).times hp).times (hp.times hp)))).add (((((num 3).times hp).times (hp.times (ht.times he))).add (((num 12).times hp).times (hp.times ht))).add ((((num 9).times hp).times (hp.times (hm.times hm))).add ((negPair74 (((num 20).times hp).times (hp.times (hm.times he)))).add (((num 6).times hp).times (hp.times hm)))))).add ((((((num 12).times hp).times (hp.times (he.times he))).add (negPair74 (((num 12).times hp).times (hp.times he)))).add ((negPair74 ((num 12).times (hp.times hp))).add (negPair74 (((num 4).times hp).times (ht.times ht))))).add (((negPair74 (((num 4).times hp).times (ht.times (hm.times hm)))).add (((num 6).times hp).times (ht.times (hm.times he)))).add ((negPair74 (((num 8).times hp).times (ht.times hm))).add ((negPair74 (((num 2).times hp).times (ht.times (he.times he)))).add (negPair74 (((num 8).times hp).times (ht.times he)))))))).add ((((((num 42).times (hp.times ht)).add (negPair74 (((num 24).times hp).times (hm.times hm)))).add ((((num 48).times hp).times (hm.times he)).add (negPair74 ((num 12).times (hp.times hm))))).add (((negPair74 (((num 16).times hp).times (he.times he))).add ((num 96).times (hp.times he))).add ((negPair74 ((num 24).times hp)).add ((((num 1).times ht).times (ht.times he)).add (negPair74 ((num 5).times (ht.times ht))))))).add ((((((num 5).times ht).times (hm.times hm)).add (negPair74 (((num 2).times ht).times (hm.times he)))).add ((negPair74 ((num 30).times (ht.times hm))).add ((num 12).times ht))).add ((((num 24).times (hm.times hm)).add (negPair74 ((num 112).times (hm.times he)))).add (((num 16).times hm).add (((num 64).times (he.times he)).add ((num 32).times he)))))))
  simp only [Nat.cast_one,Nat.cast_ofNat] at r
  unfold first2h at a
  have z := r.zero g (by linear_combination a)
  unfold dt2h at z
  unfold second2h
  linear_combination z


end QSR.Integration.Ord.AxisField.Lower
