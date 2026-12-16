import DataTan2g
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

theorem tanNextB2g (co : ConstantsIn O) (g : Tangent69 h O η)
    (hp : Pair74 h O η 1 p (t-p^2-2*p)) (hm : Pair74 h O η 1 m ((2-m)*m))
    (ht : Pair74 h O η 1 t (-(m+2*p)*t))
    (b : tanB2g p m t=0) (a : tanB2g p m t=0) :
    tanC2g p m t=0 := by
  have num := num2g (h:=h) (η:=η) co
  have d := ((((negPair74 (((num 2).times hp).times (hp.times hp))).add ((((num 2).times hp).times (hp.times hm)).add (negPair74 (((num 1).times hp).times (hm.times ht))))).add ((negPair74 ((num 4).times (hp.times hm))).add ((negPair74 ((num 10).times (hp.times ht))).add ((num 24).times hp)))).add (((((num 1).times hm).times (hm.times ht)).add (((num 4).times (hm.times ht)).add (negPair74 ((num 16).times hm)))).add (((num 2).times (ht.times ht)).add ((negPair74 ((num 32).times ht)).add (num 32)))))
  simp only [Nat.cast_one,Nat.cast_ofNat] at d
  unfold tanB2g at a
  have z := d.zero g (by linear_combination a)
  unfold tanB2g at b
  unfold tanC2g
  linear_combination 2*z - (-5*m
    -8*p
    -10)*b

theorem tanNextC2g (co : ConstantsIn O) (g : Tangent69 h O η)
    (hp : Pair74 h O η 1 p (t-p^2-2*p)) (hm : Pair74 h O η 1 m ((2-m)*m))
    (ht : Pair74 h O η 1 t (-(m+2*p)*t))
    (b : tanB2g p m t=0) (a : tanC2g p m t=0) :
    tanD2g p m t=0 := by
  have num := num2g (h:=h) (η:=η) co
  have d := (((((negPair74 (((num 4).times hp).times (hp.times (hp.times hp)))).add (negPair74 (((num 2).times hp).times (hp.times (hp.times hm))))).add ((((num 4).times hp).times (hp.times hp)).add ((((num 6).times hp).times (hp.times (hm.times hm))).add (negPair74 (((num 2).times hp).times (hp.times (hm.times ht))))))).add (((negPair74 (((num 12).times hp).times (hp.times hm))).add (negPair74 (((num 32).times hp).times (hp.times ht)))).add (((num 144).times (hp.times hp)).add ((((num 3).times hp).times (hm.times (hm.times ht))).add (negPair74 (((num 12).times hp).times (hm.times hm))))))).add ((((negPair74 (((num 16).times hp).times (hm.times ht))).add (negPair74 ((num 48).times (hp.times hm)))).add ((negPair74 ((num 188).times (hp.times ht))).add (((num 400).times hp).add (negPair74 (((num 1).times hm).times (hm.times (hm.times ht))))))).add (((((num 22).times hm).times (hm.times ht)).add ((negPair74 ((num 48).times (hm.times hm))).add (negPair74 ((num 48).times (hm.times ht))))).add ((negPair74 ((num 64).times hm)).add ((negPair74 ((num 272).times ht)).add (num 320))))))
  simp only [Nat.cast_one,Nat.cast_ofNat] at d
  unfold tanC2g at a
  have z := d.zero g (by linear_combination a)
  unfold tanB2g at b
  unfold tanD2g
  linear_combination 2*z - (3*m^2
    -4*m*p
    -16*m
    -64*p
    -188)*b


end QSR.Integration.Ord.AxisField.Lower
