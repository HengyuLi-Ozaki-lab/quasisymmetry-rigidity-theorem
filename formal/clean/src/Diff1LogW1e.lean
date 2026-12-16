import BridgeLogW1e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 360000000
set_option maxRecDepth 45000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
    {r p c q e Q : ResidueField O}

private theorem group10LogW1e (co : ConstantsIn O)
    (hr1 : Pair74 h O η 1 r (2*r*(c-p))) (hp1 : Pair74 h O η 1 p q)
    (hc1 : Pair74 h O η 1 c e) (hq1 : Pair74 h O η 1 q Q) :
    Pair74 h O η 1 (-9*c^4*r^2-8*c^3*p*r^2-16*c^3*p*r-96*c^3*r^3
    -79*c^3*r^2-23*c^3*r+64*c^2*p^2*r^2-26*c^2*p^2*r
    -221*c^2*p*r^2-33*c^2*p*r+32*c^2*q*r^2-8*c^2*q*r)
      (32*Q*c^2*r^2-8*Q*c^2*r-36*c^5*r^2+4*c^4*p*r^2
    -32*c^4*p*r-576*c^4*r^3-316*c^4*r^2-46*c^4*r
    -36*c^3*e*r^2+288*c^3*p^2*r^2-20*c^3*p^2*r+576*c^3*p*r^3
    -568*c^3*p*r^2-20*c^3*p*r+120*c^3*q*r^2-32*c^3*q*r
    -24*c^2*e*p*r^2-48*c^2*e*p*r-288*c^2*e*r^3-237*c^2*e*r^2
    -69*c^2*e*r-256*c^2*p^3*r^2+52*c^2*p^3*r+884*c^2*p^2*r^2
    +66*c^2*p^2*r-36*c^2*p*q*r-221*c^2*q*r^2-33*c^2*q*r
    +128*c*e*p^2*r^2-52*c*e*p^2*r-442*c*e*p*r^2-66*c*e*p*r
    +64*c*e*q*r^2-16*c*e*q*r) := by
  have num (n:ℕ) : Pair74 h O η 1 (n:ResidueField O) 0 := by
    simpa only [map_natCast] using Pair74.cst (h:=h) (η:=η) co (n:ℂ)
  have hr2 := hr1.times hr1
  have hr3 := hr1.times hr2
  have hp2 := hp1.times hp1
  have hc2 := hc1.times hc1
  have hc3 := hc1.times hc2
  have hc4 := hc2.times hc2
  have d := ((((negPair74 ((num 9).times (hr2.times hc4))).add ((negPair74 (((num 8).times hr2).times (hp1.times hc3))).add (negPair74 (((num 16).times hr1).times (hp1.times hc3))))).add ((negPair74 ((num 96).times (hr3.times hc3))).add ((negPair74 ((num 79).times (hr2.times hc3))).add (negPair74 ((num 23).times (hr1.times hc3)))))).add (((((num 64).times hr2).times (hp2.times hc2)).add ((negPair74 (((num 26).times hr1).times (hp2.times hc2))).add (negPair74 (((num 221).times hr2).times (hp1.times hc2))))).add ((negPair74 (((num 33).times hr1).times (hp1.times hc2))).add ((((num 32).times hr2).times (hc2.times hq1)).add (negPair74 (((num 8).times hr1).times (hc2.times hq1)))))))
  simp only [Nat.cast_one,Nat.cast_ofNat] at d
  convert d using 1 <;> ring

private theorem group11LogW1e (co : ConstantsIn O)
    (hr1 : Pair74 h O η 1 r (2*r*(c-p))) (hp1 : Pair74 h O η 1 p q)
    (hc1 : Pair74 h O η 1 c e) (hq1 : Pair74 h O η 1 q Q) :
    Pair74 h O η 1 (-48*c^2*r^3+16*c^2*r^2+8*c^2*r+120*c*p^3*r
    -48*c*p^3-158*c*p^2*r^2-451*c*p^2*r-37*c*p^2
    +64*c*p*q*r-16*c*p*q+32*c*p*r^3-142*c*p*r^2)
      (64*Q*c*p*r-16*Q*c*p-288*c^3*r^3+64*c^3*r^2
    +16*c^3*r+240*c^2*p^3*r-632*c^2*p^2*r^2-902*c^2*p^2*r
    +128*c^2*p*q*r+480*c^2*p*r^3-632*c^2*p*r^2-16*c^2*p*r
    -96*c*e*r^3+32*c*e*r^2+16*c*e*r-240*c*p^4*r
    +632*c*p^3*r^2+902*c*p^3*r+232*c*p^2*q*r-144*c*p^2*q
    -192*c*p^2*r^3+568*c*p^2*r^2-316*c*p*q*r^2-902*c*p*q*r
    -74*c*p*q+64*c*q^2*r-16*c*q^2+32*c*q*r^3
    -142*c*q*r^2+120*e*p^3*r-48*e*p^3-158*e*p^2*r^2
    -451*e*p^2*r-37*e*p^2+64*e*p*q*r-16*e*p*q
    +32*e*p*r^3-142*e*p*r^2) := by
  have num (n:ℕ) : Pair74 h O η 1 (n:ResidueField O) 0 := by
    simpa only [map_natCast] using Pair74.cst (h:=h) (η:=η) co (n:ℂ)
  have hr2 := hr1.times hr1
  have hr3 := hr1.times hr2
  have hp2 := hp1.times hp1
  have hp3 := hp1.times hp2
  have hc2 := hc1.times hc1
  have d := ((((negPair74 ((num 48).times (hr3.times hc2))).add (((num 16).times (hr2.times hc2)).add ((num 8).times (hr1.times hc2)))).add ((((num 120).times hr1).times (hp3.times hc1)).add ((negPair74 ((num 48).times (hp3.times hc1))).add (negPair74 (((num 158).times hr2).times (hp2.times hc1)))))).add (((negPair74 (((num 451).times hr1).times (hp2.times hc1))).add ((negPair74 ((num 37).times (hp2.times hc1))).add (((num 64).times hr1).times (hp1.times (hc1.times hq1))))).add ((negPair74 (((num 16).times hp1).times (hc1.times hq1))).add ((((num 32).times hr3).times (hp1.times hc1)).add (negPair74 (((num 142).times hr2).times (hp1.times hc1)))))))
  simp only [Nat.cast_one,Nat.cast_ofNat] at d
  convert d using 1 <;> ring

private theorem group12LogW1e (co : ConstantsIn O)
    (hr1 : Pair74 h O η 1 r (2*r*(c-p))) (hp1 : Pair74 h O η 1 p q)
    (hc1 : Pair74 h O η 1 c e) (hq1 : Pair74 h O η 1 q Q) :
    Pair74 h O η 1 (-16*c*p*r+46*c*p-63*c*q*r^2-86*c*q*r
    -23*c*q+4*c*r^3+120*c*r^2+116*c*r
    +16*p^4*r+95*p^4-48*p^3*r^2-217*p^3*r)
      (-63*Q*c*r^2-86*Q*c*r-23*Q*c-32*c^2*p*r
    -252*c^2*q*r^2-172*c^2*q*r+24*c^2*r^3+480*c^2*r^2
    +232*c^2*r+32*c*p^4*r-192*c*p^3*r^2-434*c*p^3*r
    +32*c*p^2*r+252*c*p*q*r^2+172*c*p*q*r-24*c*p*r^3
    -480*c*p*r^2-232*c*p*r-16*c*q*r+46*c*q
    -16*e*p*r+46*e*p-63*e*q*r^2-86*e*q*r
    -23*e*q+4*e*r^3+120*e*r^2+116*e*r
    -32*p^5*r+192*p^4*r^2+434*p^4*r+64*p^3*q*r
    +380*p^3*q-144*p^2*q*r^2-651*p^2*q*r) := by
  have num (n:ℕ) : Pair74 h O η 1 (n:ResidueField O) 0 := by
    simpa only [map_natCast] using Pair74.cst (h:=h) (η:=η) co (n:ℂ)
  have hr2 := hr1.times hr1
  have hr3 := hr1.times hr2
  have hp2 := hp1.times hp1
  have hp3 := hp1.times hp2
  have hp4 := hp2.times hp2
  have d := ((((negPair74 (((num 16).times hr1).times (hp1.times hc1))).add (((num 46).times (hp1.times hc1)).add (negPair74 (((num 63).times hr2).times (hc1.times hq1))))).add ((negPair74 (((num 86).times hr1).times (hc1.times hq1))).add ((negPair74 ((num 23).times (hc1.times hq1))).add ((num 4).times (hr3.times hc1))))).add ((((num 120).times (hr2.times hc1)).add (((num 116).times (hr1.times hc1)).add ((num 16).times (hr1.times hp4)))).add (((num 95).times hp4).add ((negPair74 ((num 48).times (hr2.times hp3))).add (negPair74 ((num 217).times (hr1.times hp3)))))))
  simp only [Nat.cast_one,Nat.cast_ofNat] at d
  convert d using 1 <;> ring

private theorem group13LogW1e (co : ConstantsIn O)
    (hr1 : Pair74 h O η 1 r (2*r*(c-p))) (hp1 : Pair74 h O η 1 p q)
    (hc1 : Pair74 h O η 1 c e) (hq1 : Pair74 h O η 1 q Q) :
    Pair74 h O η 1 (-277*p^3+8*p^2*q*r+48*p^2*q+4*p^2*r^3
    -120*p^2*r^2-448*p^2*r-268*p^2-24*p*q*r^2
    -88*p*q*r-64*p*q-6*p*r^3-50*p*r^2)
      (8*Q*p^2*r+48*Q*p^2-24*Q*p*r^2-88*Q*p*r
    -64*Q*p+16*c*p^2*q*r+24*c*p^2*r^3-480*c*p^2*r^2
    -896*c*p^2*r-96*c*p*q*r^2-176*c*p*q*r-36*c*p*r^3
    -200*c*p*r^2-16*p^3*q*r-24*p^3*r^3+480*p^3*r^2
    +896*p^3*r+96*p^2*q*r^2+176*p^2*q*r-831*p^2*q
    +36*p^2*r^3+200*p^2*r^2+16*p*q^2*r+96*p*q^2
    +8*p*q*r^3-240*p*q*r^2-896*p*q*r-536*p*q
    -24*q^2*r^2-88*q^2*r-64*q^2-6*q*r^3
    -50*q*r^2) := by
  have num (n:ℕ) : Pair74 h O η 1 (n:ResidueField O) 0 := by
    simpa only [map_natCast] using Pair74.cst (h:=h) (η:=η) co (n:ℂ)
  have hr2 := hr1.times hr1
  have hr3 := hr1.times hr2
  have hp2 := hp1.times hp1
  have hp3 := hp1.times hp2
  have d := ((((negPair74 ((num 277).times hp3)).add ((((num 8).times hr1).times (hp2.times hq1)).add ((num 48).times (hp2.times hq1)))).add (((num 4).times (hr3.times hp2)).add ((negPair74 ((num 120).times (hr2.times hp2))).add (negPair74 ((num 448).times (hr1.times hp2)))))).add (((negPair74 ((num 268).times hp2)).add ((negPair74 (((num 24).times hr2).times (hp1.times hq1))).add (negPair74 (((num 88).times hr1).times (hp1.times hq1))))).add ((negPair74 ((num 64).times (hp1.times hq1))).add ((negPair74 ((num 6).times (hr3.times hp1))).add (negPair74 ((num 50).times (hr2.times hp1)))))))
  simp only [Nat.cast_one,Nat.cast_ofNat] at d
  convert d using 1 <;> ring

private theorem group14LogW1e (co : ConstantsIn O)
    (hr1 : Pair74 h O η 1 r (2*r*(c-p))) (hp1 : Pair74 h O η 1 p q)
    (hc1 : Pair74 h O η 1 c e) (hq1 : Pair74 h O η 1 q Q) :
    Pair74 h O η 1 (30*p*r+74*p+2*q*r^3-62*q*r^2
    -130*q*r-66*q-40*r^3-40*r^2
    +40*r+40)
      (2*Q*r^3-62*Q*r^2-130*Q*r-66*Q
    +60*c*p*r+12*c*q*r^3-248*c*q*r^2-260*c*q*r
    -240*c*r^3-160*c*r^2+80*c*r-60*p^2*r
    -12*p*q*r^3+248*p*q*r^2+260*p*q*r+240*p*r^3
    +160*p*r^2-80*p*r+30*q*r+74*q) := by
  have num (n:ℕ) : Pair74 h O η 1 (n:ResidueField O) 0 := by
    simpa only [map_natCast] using Pair74.cst (h:=h) (η:=η) co (n:ℂ)
  have hr2 := hr1.times hr1
  have hr3 := hr1.times hr2
  have d := (((((num 30).times (hr1.times hp1)).add ((num 74).times hp1)).add (((num 2).times (hr3.times hq1)).add ((negPair74 ((num 62).times (hr2.times hq1))).add (negPair74 ((num 130).times (hr1.times hq1)))))).add (((negPair74 ((num 66).times hq1)).add (negPair74 ((num 40).times hr3))).add ((negPair74 ((num 40).times hr2)).add (((num 40).times hr1).add (num 40)))))
  simp only [Nat.cast_one,Nat.cast_ofNat] at d
  convert d using 1 <;> ring

theorem d1LogW1e (co : ConstantsIn O)
    (hr1 : Pair74 h O η 1 r (2*r*(c-p))) (hp1 : Pair74 h O η 1 p q)
    (hc1 : Pair74 h O η 1 c e) (hq1 : Pair74 h O η 1 q Q)
    (g : LogW1e h O η) (obs : row1W2d r p c q=0) :
    derivative1W2d r p c q e Q=0 := by
  have w := (((group10LogW1e co hr1 hp1 hc1 hq1).add (group11LogW1e co hr1 hp1 hc1 hq1)).add ((group12LogW1e co hr1 hp1 hc1 hq1).add ((group13LogW1e co hr1 hp1 hc1 hq1).add (group14LogW1e co hr1 hp1 hc1 hq1))))
  unfold row1W2d at obs
  have val := w.zeroLogW1e g (by linear_combination obs)
  unfold derivative1W2d
  linear_combination val

end QSR.Integration.Ord.AxisField.Lower
