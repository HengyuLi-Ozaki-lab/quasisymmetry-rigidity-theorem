import DataHom2g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 140000000
set_option maxRecDepth 85000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m₀ : Mark Ω B Ψ}
variable {h : Ready u m₀} {O : ValuationSubring K} {η : K}
variable {p m t : ResidueField O}

theorem nextB2g (co : ConstantsIn O) (g : Tangent69 h O η)
    (hp : Pair74 h O η 1 p (t-p^2-2*p)) (hm : Pair74 h O η 1 m ((2-p-m)*m))
    (ht : Pair74 h O η 1 t (2*m*(p+2)-2*(m+p)*t))
    (b : homB2g p m t=0) (a : homB2g p m t=0) :
    homC2g p m t=0 := by
  have num := num2g (h:=h) (η:=η) co
  have d := ((((negPair74 (((num 1).times hp).times (hp.times hp))).add ((((num 2).times hp).times (hp.times hm)).add (negPair74 (((num 1).times hp).times (hm.times hm))))).add ((negPair74 ((num 10).times (hp.times hm))).add ((negPair74 ((num 5).times (hp.times ht))).add ((num 12).times hp)))).add (((((num 1).times hm).times (hm.times ht)).add ((negPair74 ((num 2).times (hm.times hm))).add ((num 2).times (hm.times ht)))).add ((((num 8).times hm).add ((num 1).times (ht.times ht))).add ((negPair74 ((num 16).times ht)).add (num 16)))))
  simp only [Nat.cast_one,Nat.cast_ofNat] at d
  unfold homB2g at a
  have z := d.zero g (by linear_combination a)
  unfold homB2g at b
  unfold homC2g
  linear_combination z - (-4*m
    -4*p
    -5)*b

theorem nextC2g (co : ConstantsIn O) (g : Tangent69 h O η)
    (hp : Pair74 h O η 1 p (t-p^2-2*p)) (hm : Pair74 h O η 1 m ((2-p-m)*m))
    (ht : Pair74 h O η 1 t (2*m*(p+2)-2*(m+p)*t))
    (b : homB2g p m t=0) (a : homC2g p m t=0) :
    homD2g p m t=0 := by
  have num := num2g (h:=h) (η:=η) co
  have d := (((((negPair74 (((num 1).times hp).times (hp.times (hp.times hp)))).add (negPair74 (((num 2).times hp).times (hp.times (hp.times hm))))).add ((((num 1).times hp).times (hp.times hp)).add (((num 5).times hp).times (hp.times (hm.times hm))))).add (((negPair74 (((num 24).times hp).times (hp.times hm))).add (negPair74 (((num 8).times hp).times (hp.times ht)))).add (((num 36).times (hp.times hp)).add (negPair74 (((num 37).times hp).times (hm.times hm)))))).add ((((negPair74 ((num 30).times (hp.times hm))).add (negPair74 ((num 47).times (hp.times ht)))).add (((num 100).times hp).add (((num 10).times hm).times (hm.times ht)))).add ((((num 14).times (hm.times hm)).add (negPair74 ((num 20).times (hm.times ht)))).add (((num 56).times hm).add ((negPair74 ((num 68).times ht)).add (num 80))))))
  simp only [Nat.cast_one,Nat.cast_ofNat] at d
  unfold homC2g at a
  have z := d.zero g (by linear_combination a)
  unfold homB2g at b
  unfold homD2g
  linear_combination z - (-16*p
    -47)*b


end QSR.Integration.Ord.AxisField.Lower
