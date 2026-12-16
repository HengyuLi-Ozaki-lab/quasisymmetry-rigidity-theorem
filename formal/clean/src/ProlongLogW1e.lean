import BridgeLogW1e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 85000000
set_option maxRecDepth 45000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
    {a z p c q e Q : ResidueField O}

private theorem integerLogW1e (co : ConstantsIn O) (j : ℕ) :
    Pair74 h O η 1 (j:ResidueField O) 0 := by
  simpa only [map_natCast] using (Pair74.cst (h:=h) (η:=η) co (j:ℂ))

private theorem block0LogW1e (co : ConstantsIn O)
    (ha1 : Pair74 h O η 1 a 0) (hz1 : Pair74 h O η 1 z (z*(c-p)))
    (hp1 : Pair74 h O η 1 p q) (hc1 : Pair74 h O η 1 c e) (hq1 : Pair74 h O η 1 q Q) :
    Pair74 h O η 1
      (9*a^8*p^4-12*a^8*p^3+6*a^8*p^2*q+4*a^8*p^2
    -4*a^8*p*q+a^8*q^2+6*a^6*c^2*p^2*z^2-4*a^6*c^2*p*z^2
    +2*a^6*c^2*q*z^2+12*a^6*c*p^3*z^2-17*a^6*c*p^2*z^2)
      (6*Q*a^8*p^2-4*Q*a^8*p+2*Q*a^8*q+2*Q*a^6*c^2*z^2
    +36*a^8*p^3*q-36*a^8*p^2*q+12*a^8*p*q^2+8*a^8*p*q
    -4*a^8*q^2+12*a^6*c^3*p^2*z^2-8*a^6*c^3*p*z^2+4*a^6*c^3*q*z^2
    +12*a^6*c^2*p^3*z^2-26*a^6*c^2*p^2*z^2+8*a^6*c^2*p*q*z^2-4*a^6*c^2*q*z^2
    +12*a^6*c*e*p^2*z^2-8*a^6*c*e*p*z^2+4*a^6*c*e*q*z^2-24*a^6*c*p^4*z^2
    +34*a^6*c*p^3*z^2+36*a^6*c*p^2*q*z^2-34*a^6*c*p*q*z^2+12*a^6*e*p^3*z^2
    -17*a^6*e*p^2*z^2) := by
  have num := integerLogW1e (h:=h) (η:=η) co
  have ha2 := ha1.fixed ha1
  have ha3 := ha1.fixed ha2
  have ha4 := ha2.fixed ha2
  have ha5 := ha2.fixed ha3
  have ha6 := ha3.fixed ha3
  have ha7 := ha3.fixed ha4
  have ha8 := ha4.fixed ha4
  have hz2 := hz1.times hz1
  have hp2 := hp1.times hp1
  have hp3 := hp1.times hp2
  have hp4 := hp2.times hp2
  have hc2 := hc1.times hc1
  have hq2 := hq1.times hq1
  have d := (((((num 9).times (ha8.times hp4)).add (negPair74 ((num 12).times (ha8.times hp3)))).add ((((num 6).times ha8).times (hp2.times hq1)).add (((num 4).times (ha8.times hp2)).add (negPair74 (((num 4).times ha8).times (hp1.times hq1)))))).add ((((num 1).times (ha8.times hq2)).add ((((num 6).times ha6).times (hz2.times (hp2.times hc2))).add (negPair74 (((num 4).times ha6).times (hz2.times (hp1.times hc2)))))).add ((((num 2).times ha6).times (hz2.times (hc2.times hq1))).add ((((num 12).times ha6).times (hz2.times (hp3.times hc1))).add (negPair74 (((num 17).times ha6).times (hz2.times (hp2.times hc1))))))))
  simp only [Nat.cast_ofNat,Nat.cast_one] at d
  convert d using 1 <;> ring

private theorem block1LogW1e (co : ConstantsIn O)
    (ha1 : Pair74 h O η 1 a 0) (hz1 : Pair74 h O η 1 z (z*(c-p)))
    (hp1 : Pair74 h O η 1 p q) (hc1 : Pair74 h O η 1 c e) (hq1 : Pair74 h O η 1 q Q) :
    Pair74 h O η 1
      (4*a^6*c*p*q*z^2+6*a^6*c*p*z^2-3*a^6*c*q*z^2+4*a^6*p^4*z^2
    -25*a^6*p^3*z^2+6*a^6*p^2*q*z^2+64*a^6*p^2*z^2-12*a^6*p*q*z^2
    -10*a^6*p*z^2+2*a^6*q^2*z^2+16*a^6*q*z^2)
      (4*Q*a^6*c*p*z^2-3*Q*a^6*c*z^2+6*Q*a^6*p^2*z^2-12*Q*a^6*p*z^2
    +4*Q*a^6*q*z^2+16*Q*a^6*z^2+8*a^6*c^2*p*q*z^2+12*a^6*c^2*p*z^2
    -6*a^6*c^2*q*z^2+8*a^6*c*p^4*z^2-50*a^6*c*p^3*z^2+4*a^6*c*p^2*q*z^2
    +116*a^6*c*p^2*z^2-18*a^6*c*p*q*z^2-20*a^6*c*p*z^2+8*a^6*c*q^2*z^2
    +38*a^6*c*q*z^2+4*a^6*e*p*q*z^2+6*a^6*e*p*z^2-3*a^6*e*q*z^2
    -8*a^6*p^5*z^2+50*a^6*p^4*z^2+4*a^6*p^3*q*z^2-128*a^6*p^3*z^2
    -51*a^6*p^2*q*z^2+20*a^6*p^2*z^2+8*a^6*p*q^2*z^2+96*a^6*p*q*z^2
    -12*a^6*q^2*z^2-10*a^6*q*z^2) := by
  have num := integerLogW1e (h:=h) (η:=η) co
  have ha2 := ha1.fixed ha1
  have ha3 := ha1.fixed ha2
  have ha4 := ha2.fixed ha2
  have ha5 := ha2.fixed ha3
  have ha6 := ha3.fixed ha3
  have hz2 := hz1.times hz1
  have hp2 := hp1.times hp1
  have hp3 := hp1.times hp2
  have hp4 := hp2.times hp2
  have hq2 := hq1.times hq1
  have d := ((((((num 4).times (ha6.times hz2)).times (hp1.times (hc1.times hq1))).add (((num 6).times ha6).times (hz2.times (hp1.times hc1)))).add ((negPair74 (((num 3).times ha6).times (hz2.times (hc1.times hq1)))).add ((((num 4).times ha6).times (hz2.times hp4)).add (negPair74 (((num 25).times ha6).times (hz2.times hp3)))))).add (((((num 6).times ha6).times (hz2.times (hp2.times hq1))).add ((((num 64).times ha6).times (hz2.times hp2)).add (negPair74 (((num 12).times ha6).times (hz2.times (hp1.times hq1)))))).add ((negPair74 (((num 10).times ha6).times (hz2.times hp1))).add ((((num 2).times ha6).times (hz2.times hq2)).add (((num 16).times ha6).times (hz2.times hq1))))))
  simp only [Nat.cast_ofNat,Nat.cast_one] at d
  convert d using 1 <;> ring

private theorem block2LogW1e (co : ConstantsIn O)
    (ha1 : Pair74 h O η 1 a 0) (hz1 : Pair74 h O η 1 z (z*(c-p)))
    (hp1 : Pair74 h O η 1 p q) (hc1 : Pair74 h O η 1 c e) (hq1 : Pair74 h O η 1 q Q) :
    Pair74 h O η 1
      (-8*a^6*z^2+a^4*c^4*z^4+4*a^4*c^3*p*z^4-3*a^4*c^3*z^4
    +16*a^4*c^2*p^2*z^4-21*a^4*c^2*p*z^4+6*a^4*c^2*q*z^4+16*a^4*c^2*z^4
    -8*a^4*c*p^3*z^4-15*a^4*c*p^2*z^4-4*a^4*c*p*q*z^4)
      (6*Q*a^4*c^2*z^4-4*Q*a^4*c*p*z^4-16*a^6*c*z^2+16*a^6*p*z^2
    +4*a^4*c^5*z^4+12*a^4*c^4*p*z^4-12*a^4*c^4*z^4+4*a^4*c^3*e*z^4
    +48*a^4*c^3*p^2*z^4-72*a^4*c^3*p*z^4+28*a^4*c^3*q*z^4+64*a^4*c^3*z^4
    +12*a^4*c^2*e*p*z^4-9*a^4*c^2*e*z^4-96*a^4*c^2*p^3*z^4+24*a^4*c^2*p^2*z^4
    -8*a^4*c^2*p*q*z^4-64*a^4*c^2*p*z^4-21*a^4*c^2*q*z^4+32*a^4*c*e*p^2*z^4
    -42*a^4*c*e*p*z^4+12*a^4*c*e*q*z^4+32*a^4*c*e*z^4+32*a^4*c*p^4*z^4
    +60*a^4*c*p^3*z^4-8*a^4*c*p^2*q*z^4-30*a^4*c*p*q*z^4-4*a^4*c*q^2*z^4
    -8*a^4*e*p^3*z^4-15*a^4*e*p^2*z^4-4*a^4*e*p*q*z^4) := by
  have num := integerLogW1e (h:=h) (η:=η) co
  have ha2 := ha1.fixed ha1
  have ha3 := ha1.fixed ha2
  have ha4 := ha2.fixed ha2
  have ha5 := ha2.fixed ha3
  have ha6 := ha3.fixed ha3
  have hz2 := hz1.times hz1
  have hz3 := hz1.times hz2
  have hz4 := hz2.times hz2
  have hp2 := hp1.times hp1
  have hp3 := hp1.times hp2
  have hc2 := hc1.times hc1
  have hc3 := hc1.times hc2
  have hc4 := hc2.times hc2
  have d := ((((negPair74 ((num 8).times (ha6.times hz2))).add (((num 1).times ha4).times (hz4.times hc4))).add ((((num 4).times ha4).times (hz4.times (hp1.times hc3))).add ((negPair74 (((num 3).times ha4).times (hz4.times hc3))).add (((num 16).times ha4).times (hz4.times (hp2.times hc2)))))).add (((negPair74 (((num 21).times ha4).times (hz4.times (hp1.times hc2)))).add ((((num 6).times ha4).times (hz4.times (hc2.times hq1))).add (((num 16).times ha4).times (hz4.times hc2)))).add ((negPair74 (((num 8).times ha4).times (hz4.times (hp3.times hc1)))).add ((negPair74 (((num 15).times ha4).times (hz4.times (hp2.times hc1)))).add (negPair74 (((num 4).times (ha4.times hz4)).times (hp1.times (hc1.times hq1))))))))
  simp only [Nat.cast_ofNat,Nat.cast_one] at d
  convert d using 1 <;> ring

private theorem block3LogW1e (co : ConstantsIn O)
    (ha1 : Pair74 h O η 1 a 0) (hz1 : Pair74 h O η 1 z (z*(c-p)))
    (hp1 : Pair74 h O η 1 p q) (hc1 : Pair74 h O η 1 c e) (hq1 : Pair74 h O η 1 q Q) :
    Pair74 h O η 1
      (40*a^4*c*p*z^4-10*a^4*c*q*z^4-28*a^4*c*z^4+4*a^4*p^4*z^4
    -17*a^4*p^3*z^4+4*a^4*p^2*q*z^4+88*a^4*p^2*z^4-8*a^4*p*q*z^4
    -6*a^4*p*z^4+a^4*q^2*z^4+32*a^4*q*z^4)
      (-10*Q*a^4*c*z^4+4*Q*a^4*p^2*z^4-8*Q*a^4*p*z^4+2*Q*a^4*q*z^4
    +32*Q*a^4*z^4+160*a^4*c^2*p*z^4-40*a^4*c^2*q*z^4-112*a^4*c^2*z^4
    +16*a^4*c*p^4*z^4-68*a^4*c*p^3*z^4+16*a^4*c*p^2*q*z^4+192*a^4*c*p^2*z^4
    +8*a^4*c*p*q*z^4+88*a^4*c*p*z^4+4*a^4*c*q^2*z^4+168*a^4*c*q*z^4
    +40*a^4*e*p*z^4-10*a^4*e*q*z^4-28*a^4*e*z^4-16*a^4*p^5*z^4
    +68*a^4*p^4*z^4-352*a^4*p^3*z^4-19*a^4*p^2*q*z^4+24*a^4*p^2*z^4
    +4*a^4*p*q^2*z^4+48*a^4*p*q*z^4-8*a^4*q^2*z^4-6*a^4*q*z^4) := by
  have num := integerLogW1e (h:=h) (η:=η) co
  have ha2 := ha1.fixed ha1
  have ha3 := ha1.fixed ha2
  have ha4 := ha2.fixed ha2
  have hz2 := hz1.times hz1
  have hz3 := hz1.times hz2
  have hz4 := hz2.times hz2
  have hp2 := hp1.times hp1
  have hp3 := hp1.times hp2
  have hp4 := hp2.times hp2
  have hq2 := hq1.times hq1
  have d := ((((((num 40).times ha4).times (hz4.times (hp1.times hc1))).add (negPair74 (((num 10).times ha4).times (hz4.times (hc1.times hq1))))).add ((negPair74 (((num 28).times ha4).times (hz4.times hc1))).add ((((num 4).times ha4).times (hz4.times hp4)).add (negPair74 (((num 17).times ha4).times (hz4.times hp3)))))).add (((((num 4).times ha4).times (hz4.times (hp2.times hq1))).add ((((num 88).times ha4).times (hz4.times hp2)).add (negPair74 (((num 8).times ha4).times (hz4.times (hp1.times hq1)))))).add ((negPair74 (((num 6).times ha4).times (hz4.times hp1))).add ((((num 1).times ha4).times (hz4.times hq2)).add (((num 32).times ha4).times (hz4.times hq1))))))
  simp only [Nat.cast_ofNat,Nat.cast_one] at d
  convert d using 1 <;> ring

private theorem block4LogW1e (co : ConstantsIn O)
    (ha1 : Pair74 h O η 1 a 0) (hz1 : Pair74 h O η 1 z (z*(c-p)))
    (hp1 : Pair74 h O η 1 p q) (hc1 : Pair74 h O η 1 c e) (hq1 : Pair74 h O η 1 q Q) :
    Pair74 h O η 1
      (-8*a^4*z^4+4*a^2*c^4*z^6-11*a^2*c^3*z^6+3*a^2*c^2*p*z^6
    +40*a^2*c^2*z^6-14*a^2*c*p^2*z^6+18*a^2*c*p*z^6-7*a^2*c*q*z^6
    -40*a^2*c*z^6+36*a^2*p^2*z^6+2*a^2*p*z^6)
      (-7*Q*a^2*c*z^6-32*a^4*c*z^4+32*a^4*p*z^4+24*a^2*c^5*z^6
    -24*a^2*c^4*p*z^6-66*a^2*c^4*z^6+16*a^2*c^3*e*z^6+84*a^2*c^3*p*z^6
    +240*a^2*c^3*z^6-33*a^2*c^2*e*z^6-102*a^2*c^2*p^2*z^6-132*a^2*c^2*p*z^6
    -39*a^2*c^2*q*z^6-240*a^2*c^2*z^6+6*a^2*c*e*p*z^6+80*a^2*c*e*z^6
    +84*a^2*c*p^3*z^6+108*a^2*c*p^2*z^6+14*a^2*c*p*q*z^6+252*a^2*c*p*z^6
    +18*a^2*c*q*z^6-14*a^2*e*p^2*z^6+18*a^2*e*p*z^6-7*a^2*e*q*z^6
    -40*a^2*e*z^6-216*a^2*p^3*z^6-12*a^2*p^2*z^6+72*a^2*p*q*z^6
    +2*a^2*q*z^6) := by
  have num := integerLogW1e (h:=h) (η:=η) co
  have ha2 := ha1.fixed ha1
  have ha3 := ha1.fixed ha2
  have ha4 := ha2.fixed ha2
  have hz2 := hz1.times hz1
  have hz3 := hz1.times hz2
  have hz4 := hz2.times hz2
  have hz5 := hz2.times hz3
  have hz6 := hz3.times hz3
  have hp2 := hp1.times hp1
  have hc2 := hc1.times hc1
  have hc3 := hc1.times hc2
  have hc4 := hc2.times hc2
  have d := ((((negPair74 ((num 8).times (ha4.times hz4))).add (((num 4).times ha2).times (hz6.times hc4))).add ((negPair74 (((num 11).times ha2).times (hz6.times hc3))).add ((((num 3).times ha2).times (hz6.times (hp1.times hc2))).add (((num 40).times ha2).times (hz6.times hc2))))).add (((negPair74 (((num 14).times ha2).times (hz6.times (hp2.times hc1)))).add ((((num 18).times ha2).times (hz6.times (hp1.times hc1))).add (negPair74 (((num 7).times ha2).times (hz6.times (hc1.times hq1)))))).add ((negPair74 (((num 40).times ha2).times (hz6.times hc1))).add ((((num 36).times ha2).times (hz6.times hp2)).add (((num 2).times ha2).times (hz6.times hp1))))))
  simp only [Nat.cast_ofNat,Nat.cast_one] at d
  convert d using 1 <;> ring

private theorem block5LogW1e (co : ConstantsIn O)
    (ha1 : Pair74 h O η 1 a 0) (hz1 : Pair74 h O η 1 z (z*(c-p)))
    (hp1 : Pair74 h O η 1 p q) (hc1 : Pair74 h O η 1 c e) (hq1 : Pair74 h O η 1 q Q) :
    Pair74 h O η 1
      (16*a^2*q*z^6+8*a^2*z^6+16*c^2*z^8-12*c*z^8
    -2*p*z^8+8*z^8)
      (16*Q*a^2*z^6+96*a^2*c*q*z^6+48*a^2*c*z^6-96*a^2*p*q*z^6
    -48*a^2*p*z^6+128*c^3*z^8-128*c^2*p*z^8-96*c^2*z^8
    +32*c*e*z^8+80*c*p*z^8+64*c*z^8-12*e*z^8
    +16*p^2*z^8-64*p*z^8-2*q*z^8) := by
  have num := integerLogW1e (h:=h) (η:=η) co
  have ha2 := ha1.fixed ha1
  have hz2 := hz1.times hz1
  have hz3 := hz1.times hz2
  have hz4 := hz2.times hz2
  have hz5 := hz2.times hz3
  have hz6 := hz3.times hz3
  have hz7 := hz3.times hz4
  have hz8 := hz4.times hz4
  have hc2 := hc1.times hc1
  have d := (((((num 16).times ha2).times (hz6.times hq1)).add (((num 8).times (ha2.times hz6)).add ((num 16).times (hz8.times hc2)))).add ((negPair74 ((num 12).times (hz8.times hc1))).add ((negPair74 ((num 2).times (hz8.times hp1))).add ((num 8).times hz8))))
  simp only [Nat.cast_ofNat,Nat.cast_one] at d
  convert d using 1 <;> ring

theorem prolongLogW1e (co : ConstantsIn O) (g : LogW1e h O η)
    (ha : Pair74 h O η 1 a 0) (hz : Pair74 h O η 1 z (z*(c-p)))
    (hp : Pair74 h O η 1 p q) (hc : Pair74 h O η 1 c e) (hq : Pair74 h O η 1 q Q)
    (root : quadraticW2b a z p c q=0) : derivW2b a z p c q e Q=0 := by
  have d := (((block0LogW1e co ha hz hp hc hq).add ((block1LogW1e co ha hz hp hc hq).add (block2LogW1e co ha hz hp hc hq))).add ((block3LogW1e co ha hz hp hc hq).add ((block4LogW1e co ha hz hp hc hq).add (block5LogW1e co ha hz hp hc hq))))
  unfold quadraticW2b linearW2b constantW2b at root
  have out := d.zeroLogW1e g (by linear_combination root)
  unfold derivW2b
  linear_combination out

end QSR.Integration.Ord.AxisField.Lower
