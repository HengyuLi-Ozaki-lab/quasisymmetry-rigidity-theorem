import Base2h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000

noncomputable def station2h {F : Type} [CommRing F] (p t : F) : F :=
    6*p^5
    -9*p^4*t
    +55*p^3*t
    -72*p^3
    -24*p^2*t^2
    +132*p^2*t
    -96*p^2
    +4*p*t^3
    -49*p*t^2
    +36*p*t
    -t^3
    +16*t^2
    -16*t

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m₀ : Mark Ω B Ψ}
variable {h : Ready u m₀} {O : ValuationSubring K} {η : K}
variable {p m t e : ResidueField O}

theorem force_speed2h (co : ConstantsIn O) (g : Tangent69 h O η)
    (hp : Pair74 h O η 1 p (t-p^2-2*p))
    (ht : Pair74 h O η 1 t 0)
    (hm : Pair74 h O η 1 m ((2-p-m)*m+2*p*e)) (he : Pair74 h O η 1 e (e*(2-m)))
    (f0 : obs2h p t m e=0) (d0 : dt2h p t m e=0)
    (nt : t≠0) (nq : t-p^2-2*p≠0) : station2h p t=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have num := num2g (h:=h) (η:=η) co
  have a := ((hp.num 2).add (negPair74 ht)).add (num 4)
  simp only [Nat.cast_ofNat,neg_zero,add_zero] at a
  have unit : 2*p-t+4≠0 := by
    intro z
    exact mul_ne_zero two_ne_zero nq (a.zero g (by linear_combination z))
  unfold dt2h at d0
  unfold obs2h at f0
  have r := (((negPair74 ((num 2).times (hp.times ht))).add (((num 2).times (hp.times hm)).add (negPair74 ((num 4).times (hp.times he))))).add (((negPair74 ((num 2).times (ht.times hm))).add ((num 2).times (ht.times he))).add (((num 4).times hm).add (negPair74 ((num 8).times he)))))
  simp only [Nat.cast_one,Nat.cast_ofNat] at r
  have d1 := r.zero g (by linear_combination d0)
  have zz : -8*e^2*p
    +4*e^2*t
    -16*e^2
    +16*e*m*p
    -10*e*m*t
    +32*e*m
    +16*e*p^2
    -12*e*p*t
    +24*e*p
    -16*e
    -6*m^2*p
    +6*m^2*t
    -12*m^2
    -8*m*p^2
    +10*m*p*t
    -12*m*p
    -2*m*t
    +8*m
    +6*p^2*t
    +4*p*t
    -2*t^2=0 := by
    linear_combination d1+(2*e
    -2*m
    -2*p)*d0
  have y : -4*m*p^3
    +6*m*p^2*t
    -4*m*p*t^2
    +16*m*p*t
    +48*m*p
    +4*m*t^2
    -64*m*t
    +64*m
    +4*p^4
    -6*p^3*t
    +8*p^3
    -2*p^2*t^2
    +52*p^2*t
    -48*p^2
    -14*p*t^2
    +64*p*t
    -160*p
    +2*t^3
    -40*t^2
    +160*t
    -128=0 := by
    linear_combination (-4*p
    +2*t
    -8)*f0-(2*m*p
    -m*t
    +4*m
    -2*p^2
    -p*t
    +16*p
    -32)*d0
  have z : -64*m*p^3*t
    +64*m*p^2*t^2
    -256*m*p^2*t
    -16*m*p*t^3
    +144*m*p*t^2
    -256*m*p*t
    -8*m*t^3
    +32*m*t^2
    -32*p^4*t
    +32*p^3*t^2
    -8*p^2*t^3
    -64*p^2*t^2
    +384*p^2*t
    +48*p*t^3
    -320*p*t^2
    +512*p*t
    -8*t^4
    +64*t^3
    -128*t^2=0 := by
    linear_combination (-4*p
    +2*t
    -8)^2*zz-(32*e*p^2
    -32*e*p*t
    +128*e*p
    +8*e*t^2
    -64*e*t
    +128*e
    -48*m*p^2
    +48*m*p*t
    -192*m*p
    -12*m*t^2
    +96*m*t
    -192*m
    -64*p^3
    +64*p^2*t
    -224*p^2
    -16*p*t^2
    +112*p*t
    -128*p
    -32*t
    +128)*d0
  apply (mul_right_injective₀ (show 16*t*(2*p-t+4)^2≠0 from
    mul_ne_zero (mul_ne_zero (by norm_num) nt) (pow_ne_zero 2 unit)))
  unfold station2h
  linear_combination (-4*p^3
    +6*p^2*t
    -4*p*t^2
    +16*p*t
    +48*p
    +4*t^2
    -64*t
    +64)*z-(-64*p^3*t
    +64*p^2*t^2
    -256*p^2*t
    -16*p*t^3
    +144*p*t^2
    -256*p*t
    -8*t^3
    +32*t^2)*y

theorem moving_speed2h (co : ConstantsIn O) (g : Tangent69 h O η)
    (hp : Pair74 h O η 1 p (t-p^2-2*p))
    (ht : Pair74 h O η 1 t (dt2h p t m e))
    (hm : Pair74 h O η 1 m ((2-p-m)*m+2*p*e)) (he : Pair74 h O η 1 e (e*(2-m)))
    (f0 : obs2h p t m e=0) (nt : t≠0) (nq : t-p^2-2*p≠0) :
    dt2h p t m e≠0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  intro bad
  rw [bad] at ht
  have z0 := force_speed2h co g hp ht hm he f0 bad nt nq
  unfold station2h at z0
  have num := num2g (h:=h) (η:=η) co
  have r0 := ((((((num 6).times (hp.times hp)).times (hp.times (hp.times hp))).add ((negPair74 (((num 9).times (hp.times hp)).times (hp.times (hp.times ht)))).add (((num 55).times hp).times (hp.times (hp.times ht))))).add ((negPair74 (((num 72).times hp).times (hp.times hp))).add ((negPair74 (((num 24).times hp).times (hp.times (ht.times ht)))).add (((num 132).times hp).times (hp.times ht))))).add (((negPair74 ((num 96).times (hp.times hp))).add ((((num 4).times hp).times (ht.times (ht.times ht))).add (negPair74 (((num 49).times hp).times (ht.times ht))))).add ((((num 36).times (hp.times ht)).add (negPair74 (((num 1).times ht).times (ht.times ht)))).add (((num 16).times (ht.times ht)).add (negPair74 ((num 16).times ht))))))
  simp only [Nat.cast_one,Nat.cast_ofNat] at r0
  have u0 := r0.zero g (by linear_combination z0)
  have z1 : 30*p^4
    -36*p^3*t
    +165*p^2*t
    -216*p^2
    -48*p*t^2
    +264*p*t
    -192*p
    +4*t^3
    -49*t^2
    +36*t=0 := by
    apply (mul_right_injective₀ nq)
    linear_combination u0
  have r1 := ((((((num 30).times hp).times (hp.times (hp.times hp))).add (negPair74 (((num 36).times hp).times (hp.times (hp.times ht))))).add ((((num 165).times hp).times (hp.times ht)).add ((negPair74 ((num 216).times (hp.times hp))).add (negPair74 (((num 48).times hp).times (ht.times ht)))))).add ((((num 264).times (hp.times ht)).add (negPair74 ((num 192).times hp))).add ((((num 4).times ht).times (ht.times ht)).add ((negPair74 ((num 49).times (ht.times ht))).add ((num 36).times ht)))))
  simp only [Nat.cast_one,Nat.cast_ofNat] at r1
  have u1 := r1.zero g (by linear_combination z1)
  have z2 : 120*p^3
    -108*p^2*t
    +330*p*t
    -432*p
    -48*t^2
    +264*t
    -192=0 := by
    apply (mul_right_injective₀ nq)
    linear_combination u1
  have r2 := (((((num 120).times hp).times (hp.times hp)).add ((negPair74 (((num 108).times hp).times (hp.times ht))).add ((num 330).times (hp.times ht)))).add (((negPair74 ((num 432).times hp)).add (negPair74 ((num 48).times (ht.times ht)))).add (((num 264).times ht).add (negPair74 (num 192)))))
  simp only [Nat.cast_one,Nat.cast_ofNat] at r2
  have u2 := r2.zero g (by linear_combination z2)
  have z3 : 360*p^2
    -216*p*t
    +330*t
    -432=0 := by
    apply (mul_right_injective₀ nq)
    linear_combination u2
  have r3 := ((((num 360).times (hp.times hp)).add (negPair74 ((num 216).times (hp.times ht)))).add (((num 330).times ht).add (negPair74 (num 432))))
  simp only [Nat.cast_one,Nat.cast_ofNat] at r3
  have u3 := r3.zero g (by linear_combination z3)
  have z4 : 720*p
    -216*t=0 := by
    apply (mul_right_injective₀ nq)
    linear_combination u3
  have r4 := (((num 720).times hp).add (negPair74 ((num 216).times ht)))
  simp only [Nat.cast_one,Nat.cast_ofNat] at r4
  have u4 := r4.zero g (by linear_combination z4)
  have z5 : (720:ResidueField O)=0 := by
    apply (mul_right_injective₀ nq)
    linear_combination u4
  norm_num at z5

end QSR.Integration.Ord.AxisField.Lower
