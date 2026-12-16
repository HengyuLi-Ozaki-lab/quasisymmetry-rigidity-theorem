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

private theorem group20LogW1e (co : ConstantsIn O)
    (hr1 : Pair74 h O η 1 r (2*r*(c-p))) (hp1 : Pair74 h O η 1 p q)
    (hc1 : Pair74 h O η 1 c e) (hq1 : Pair74 h O η 1 q Q) :
    Pair74 h O η 1 (132*c^5*r^3+12*c^5*r^2-8*c^4*p*r^3+272*c^4*p*r^2
    +96*c^4*r^4-331*c^4*r^3-107*c^4*r^2-8*c^3*p^2*r^3
    +496*c^3*p^2*r^2+264*c^3*p^2*r+864*c^3*p*r^4+1824*c^3*p*r^3)
      (792*c^6*r^3+48*c^6*r^2-840*c^5*p*r^3+1040*c^5*p*r^2
    +768*c^5*r^4-1986*c^5*r^3-428*c^5*r^2+660*c^4*e*r^3
    +60*c^4*e*r^2+896*c^4*p^2*r^2+528*c^4*p^2*r+6144*c^4*p*r^4
    +12930*c^4*p*r^3+428*c^4*p*r^2-8*c^4*q*r^3+272*c^4*q*r^2
    -32*c^3*e*p*r^3+1088*c^3*e*p*r^2+384*c^3*e*r^4-1324*c^3*e*r^3
    -428*c^3*e*r^2+48*c^3*p^3*r^3-1984*c^3*p^3*r^2-528*c^3*p^3*r
    -6912*c^3*p^2*r^4-10944*c^3*p^2*r^3-16*c^3*p*q*r^3+992*c^3*p*q*r^2
    +528*c^3*p*q*r+864*c^3*q*r^4+1824*c^3*q*r^3-24*c^2*e*p^2*r^3
    +1488*c^2*e*p^2*r^2+792*c^2*e*p^2*r+2592*c^2*e*p*r^4+5472*c^2*e*p*r^3) := by
  have num (n:ℕ) : Pair74 h O η 1 (n:ResidueField O) 0 := by
    simpa only [map_natCast] using Pair74.cst (h:=h) (η:=η) co (n:ℂ)
  have hr2 := hr1.times hr1
  have hr3 := hr1.times hr2
  have hr4 := hr2.times hr2
  have hp2 := hp1.times hp1
  have hc2 := hc1.times hc1
  have hc3 := hc1.times hc2
  have hc4 := hc2.times hc2
  have hc5 := hc2.times hc3
  have d := (((((num 132).times (hr3.times hc5)).add (((num 12).times (hr2.times hc5)).add (negPair74 (((num 8).times hr3).times (hp1.times hc4))))).add ((((num 272).times hr2).times (hp1.times hc4)).add (((num 96).times (hr4.times hc4)).add (negPair74 ((num 331).times (hr3.times hc4)))))).add (((negPair74 ((num 107).times (hr2.times hc4))).add ((negPair74 (((num 8).times hr3).times (hp2.times hc3))).add (((num 496).times hr2).times (hp2.times hc3)))).add ((((num 264).times hr1).times (hp2.times hc3)).add ((((num 864).times hr4).times (hp1.times hc3)).add (((num 1824).times hr3).times (hp1.times hc3))))))
  simp only [Nat.cast_one,Nat.cast_ofNat] at d
  convert d using 1 <;> ring

private theorem group21LogW1e (co : ConstantsIn O)
    (hr1 : Pair74 h O η 1 r (2*r*(c-p))) (hp1 : Pair74 h O η 1 p q)
    (hc1 : Pair74 h O η 1 c e) (hq1 : Pair74 h O η 1 q Q) :
    Pair74 h O η 1 (-184*c^3*p*r^2-24*c^3*p*r-40*c^3*q*r^3+132*c^3*q*r^2
    +12*c^3*q*r-930*c^3*r^4-655*c^3*r^3-144*c^3*r^2
    -99*c^3*r-576*c^2*p^3*r^3-1032*c^2*p^3*r^2+744*c^2*p^3*r)
      (-40*Q*c^3*r^3+132*Q*c^3*r^2+12*Q*c^3*r-736*c^4*p*r^2
    -48*c^4*p*r-240*c^4*q*r^3+528*c^4*q*r^2+24*c^4*q*r
    -7440*c^4*r^4-3930*c^4*r^3-576*c^4*r^2-198*c^4*r
    -3456*c^3*p^3*r^3-4128*c^3*p^3*r^2+1488*c^3*p^3*r+736*c^3*p^2*r^2
    +48*c^3*p^2*r+240*c^3*p*q*r^3-528*c^3*p*q*r^2-24*c^3*p*q*r
    +7440*c^3*p*r^4+3930*c^3*p*r^3+576*c^3*p*r^2+198*c^3*p*r
    -184*c^3*q*r^2-24*c^3*q*r-552*c^2*e*p*r^2-72*c^2*e*p*r
    -120*c^2*e*q*r^3+396*c^2*e*q*r^2+36*c^2*e*q*r-2790*c^2*e*r^4
    -1965*c^2*e*r^3-432*c^2*e*r^2-297*c^2*e*r+3456*c^2*p^4*r^3
    +4128*c^2*p^4*r^2-1488*c^2*p^4*r-1728*c^2*p^2*q*r^3-3096*c^2*p^2*q*r^2
    +2232*c^2*p^2*q*r-1152*c*e*p^3*r^3-2064*c*e*p^3*r^2+1488*c*e*p^3*r) := by
  have num (n:ℕ) : Pair74 h O η 1 (n:ResidueField O) 0 := by
    simpa only [map_natCast] using Pair74.cst (h:=h) (η:=η) co (n:ℂ)
  have hr2 := hr1.times hr1
  have hr3 := hr1.times hr2
  have hr4 := hr2.times hr2
  have hp2 := hp1.times hp1
  have hp3 := hp1.times hp2
  have hc2 := hc1.times hc1
  have hc3 := hc1.times hc2
  have d := ((((negPair74 (((num 184).times hr2).times (hp1.times hc3))).add ((negPair74 (((num 24).times hr1).times (hp1.times hc3))).add (negPair74 (((num 40).times hr3).times (hc3.times hq1))))).add ((((num 132).times hr2).times (hc3.times hq1)).add ((((num 12).times hr1).times (hc3.times hq1)).add (negPair74 ((num 930).times (hr4.times hc3)))))).add (((negPair74 ((num 655).times (hr3.times hc3))).add ((negPair74 ((num 144).times (hr2.times hc3))).add (negPair74 ((num 99).times (hr1.times hc3))))).add ((negPair74 (((num 576).times hr3).times (hp3.times hc2))).add ((negPair74 (((num 1032).times hr2).times (hp3.times hc2))).add (((num 744).times hr1).times (hp3.times hc2))))))
  simp only [Nat.cast_one,Nat.cast_ofNat] at d
  convert d using 1 <;> ring

private theorem group22LogW1e (co : ConstantsIn O)
    (hr1 : Pair74 h O η 1 r (2*r*(c-p))) (hp1 : Pair74 h O η 1 p q)
    (hc1 : Pair74 h O η 1 c e) (hq1 : Pair74 h O η 1 q Q) :
    Pair74 h O η 1 (2424*c^2*p^2*r^3+3266*c^2*p^2*r^2-598*c^2*p^2*r-288*c^2*p*q*r^3
    -516*c^2*p*q*r^2+252*c^2*p*q*r+326*c^2*p*r^4-2849*c^2*p*r^3
    -2096*c^2*p*r^2+119*c^2*p*r+212*c^2*q*r^3+144*c^2*q*r^2)
      (-288*Q*c^2*p*r^3-516*Q*c^2*p*r^2+252*Q*c^2*p*r+212*Q*c^2*r^3
    +144*Q*c^2*r^2+14544*c^3*p^2*r^3+13064*c^3*p^2*r^2-1196*c^3*p^2*r
    -1728*c^3*p*q*r^3-2064*c^3*p*q*r^2+504*c^3*p*q*r+2608*c^3*p*r^4
    -17094*c^3*p*r^3-8384*c^3*p*r^2+238*c^3*p*r+1272*c^3*q*r^3
    +576*c^3*q*r^2-14544*c^2*p^3*r^3-13064*c^2*p^3*r^2+1196*c^2*p^3*r
    +1728*c^2*p^2*q*r^3+2064*c^2*p^2*q*r^2-504*c^2*p^2*q*r-2608*c^2*p^2*r^4
    +17094*c^2*p^2*r^3+8384*c^2*p^2*r^2-238*c^2*p^2*r+3576*c^2*p*q*r^3
    +5956*c^2*p*q*r^2-1196*c^2*p*q*r-288*c^2*q^2*r^3-516*c^2*q^2*r^2
    +252*c^2*q^2*r+326*c^2*q*r^4-2849*c^2*q*r^3-2096*c^2*q*r^2
    +119*c^2*q*r+4848*c*e*p^2*r^3+6532*c*e*p^2*r^2-1196*c*e*p^2*r
    -576*c*e*p*q*r^3-1032*c*e*p*q*r^2+504*c*e*p*q*r+652*c*e*p*r^4
    -5698*c*e*p*r^3-4192*c*e*p*r^2+238*c*e*p*r+424*c*e*q*r^3
    +288*c*e*q*r^2) := by
  have num (n:ℕ) : Pair74 h O η 1 (n:ResidueField O) 0 := by
    simpa only [map_natCast] using Pair74.cst (h:=h) (η:=η) co (n:ℂ)
  have hr2 := hr1.times hr1
  have hr3 := hr1.times hr2
  have hr4 := hr2.times hr2
  have hp2 := hp1.times hp1
  have hc2 := hc1.times hc1
  have d := ((((((num 2424).times hr3).times (hp2.times hc2)).add ((((num 3266).times hr2).times (hp2.times hc2)).add (negPair74 (((num 598).times hr1).times (hp2.times hc2))))).add ((negPair74 (((num 288).times hr3).times (hp1.times (hc2.times hq1)))).add ((negPair74 (((num 516).times hr2).times (hp1.times (hc2.times hq1)))).add (((num 252).times hr1).times (hp1.times (hc2.times hq1)))))).add (((((num 326).times hr4).times (hp1.times hc2)).add ((negPair74 (((num 2849).times hr3).times (hp1.times hc2))).add (negPair74 (((num 2096).times hr2).times (hp1.times hc2))))).add ((((num 119).times hr1).times (hp1.times hc2)).add ((((num 212).times hr3).times (hc2.times hq1)).add (((num 144).times hr2).times (hc2.times hq1))))))
  simp only [Nat.cast_one,Nat.cast_ofNat] at d
  convert d using 1 <;> ring

private theorem group23LogW1e (co : ConstantsIn O)
    (hr1 : Pair74 h O η 1 r (2*r*(c-p))) (hp1 : Pair74 h O η 1 p q)
    (hc1 : Pair74 h O η 1 c e) (hq1 : Pair74 h O η 1 q Q) :
    Pair74 h O η 1 (-68*c^2*q*r+384*c^2*r^5+784*c^2*r^4+176*c^2*r^3
    -216*c^2*r^2+8*c^2*r-984*c*p^4*r^2-1460*c*p^4*r
    +684*c*p^4+1056*c*p^3*r^3+5168*c*p^3*r^2+4456*c*p^3*r)
      (-68*Q*c^2*r-136*c^3*q*r+3840*c^3*r^5+6272*c^3*r^4
    +1056*c^3*r^3-864*c^3*r^2+16*c^3*r-3936*c^2*p^4*r^2
    -2920*c^2*p^4*r+6336*c^2*p^3*r^3+20672*c^2*p^3*r^2+8912*c^2*p^3*r
    +136*c^2*p*q*r-3840*c^2*p*r^5-6272*c^2*p*r^4-1056*c^2*p*r^3
    +864*c^2*p*r^2-16*c^2*p*r-136*c*e*q*r+768*c*e*r^5
    +1568*c*e*r^4+352*c*e*r^3-432*c*e*r^2+16*c*e*r
    +3936*c*p^5*r^2+2920*c*p^5*r-6336*c*p^4*r^3-20672*c*p^4*r^2
    -8912*c*p^4*r-3936*c*p^3*q*r^2-5840*c*p^3*q*r+2736*c*p^3*q
    +3168*c*p^2*q*r^3+15504*c*p^2*q*r^2+13368*c*p^2*q*r-984*e*p^4*r^2
    -1460*e*p^4*r+684*e*p^4+1056*e*p^3*r^3+5168*e*p^3*r^2
    +4456*e*p^3*r) := by
  have num (n:ℕ) : Pair74 h O η 1 (n:ResidueField O) 0 := by
    simpa only [map_natCast] using Pair74.cst (h:=h) (η:=η) co (n:ℂ)
  have hr2 := hr1.times hr1
  have hr3 := hr1.times hr2
  have hr4 := hr2.times hr2
  have hr5 := hr2.times hr3
  have hp2 := hp1.times hp1
  have hp3 := hp1.times hp2
  have hp4 := hp2.times hp2
  have hc2 := hc1.times hc1
  have d := ((((negPair74 (((num 68).times hr1).times (hc2.times hq1))).add (((num 384).times (hr5.times hc2)).add ((num 784).times (hr4.times hc2)))).add (((num 176).times (hr3.times hc2)).add ((negPair74 ((num 216).times (hr2.times hc2))).add ((num 8).times (hr1.times hc2))))).add (((negPair74 (((num 984).times hr2).times (hp4.times hc1))).add ((negPair74 (((num 1460).times hr1).times (hp4.times hc1))).add ((num 684).times (hp4.times hc1)))).add ((((num 1056).times hr3).times (hp3.times hc1)).add ((((num 5168).times hr2).times (hp3.times hc1)).add (((num 4456).times hr1).times (hp3.times hc1))))))
  simp only [Nat.cast_one,Nat.cast_ofNat] at d
  convert d using 1 <;> ring

private theorem group24LogW1e (co : ConstantsIn O)
    (hr1 : Pair74 h O η 1 r (2*r*(c-p))) (hp1 : Pair74 h O η 1 p q)
    (hc1 : Pair74 h O η 1 c e) (hq1 : Pair74 h O η 1 q Q) :
    Pair74 h O η 1 (-456*c*p^3-528*c*p^2*q*r^2-780*c*p^2*q*r+228*c*p^2*q
    -540*c*p^2*r^4-284*c*p^2*r^3-3533*c*p^2*r^2-3126*c*p^2*r
    -297*c*p^2+384*c*p*q*r^3+1328*c*p*q*r^2+944*c*p*q*r)
      (-528*Q*c*p^2*r^2-780*Q*c*p^2*r+228*Q*c*p^2+384*Q*c*p*r^3
    +1328*Q*c*p*r^2+944*Q*c*p*r-2112*c^2*p^2*q*r^2-1560*c^2*p^2*q*r
    -4320*c^2*p^2*r^4-1704*c^2*p^2*r^3-14132*c^2*p^2*r^2-6252*c^2*p^2*r
    +2304*c^2*p*q*r^3+5312*c^2*p*q*r^2+1888*c^2*p*q*r+2112*c*p^3*q*r^2
    +1560*c*p^3*q*r+4320*c*p^3*r^4+1704*c*p^3*r^3+14132*c*p^3*r^2
    +6252*c*p^3*r-2304*c*p^2*q*r^3-5312*c*p^2*q*r^2-1888*c*p^2*q*r
    -1368*c*p^2*q-1056*c*p*q^2*r^2-1560*c*p*q^2*r+456*c*p*q^2
    -1080*c*p*q*r^4-568*c*p*q*r^3-7066*c*p*q*r^2-6252*c*p*q*r
    -594*c*p*q+384*c*q^2*r^3+1328*c*q^2*r^2+944*c*q^2*r
    -456*e*p^3-528*e*p^2*q*r^2-780*e*p^2*q*r+228*e*p^2*q
    -540*e*p^2*r^4-284*e*p^2*r^3-3533*e*p^2*r^2-3126*e*p^2*r
    -297*e*p^2+384*e*p*q*r^3+1328*e*p*q*r^2+944*e*p*q*r) := by
  have num (n:ℕ) : Pair74 h O η 1 (n:ResidueField O) 0 := by
    simpa only [map_natCast] using Pair74.cst (h:=h) (η:=η) co (n:ℂ)
  have hr2 := hr1.times hr1
  have hr3 := hr1.times hr2
  have hr4 := hr2.times hr2
  have hp2 := hp1.times hp1
  have hp3 := hp1.times hp2
  have d := ((((negPair74 ((num 456).times (hp3.times hc1))).add ((negPair74 (((num 528).times hr2).times (hp2.times (hc1.times hq1)))).add (negPair74 (((num 780).times hr1).times (hp2.times (hc1.times hq1)))))).add ((((num 228).times hp2).times (hc1.times hq1)).add ((negPair74 (((num 540).times hr4).times (hp2.times hc1))).add (negPair74 (((num 284).times hr3).times (hp2.times hc1)))))).add (((negPair74 (((num 3533).times hr2).times (hp2.times hc1))).add ((negPair74 (((num 3126).times hr1).times (hp2.times hc1))).add (negPair74 ((num 297).times (hp2.times hc1))))).add ((((num 384).times hr3).times (hp1.times (hc1.times hq1))).add ((((num 1328).times hr2).times (hp1.times (hc1.times hq1))).add (((num 944).times hr1).times (hp1.times (hc1.times hq1)))))))
  simp only [Nat.cast_one,Nat.cast_ofNat] at d
  convert d using 1 <;> ring

private theorem group25LogW1e (co : ConstantsIn O)
    (hr1 : Pair74 h O η 1 r (2*r*(c-p))) (hp1 : Pair74 h O η 1 p q)
    (hc1 : Pair74 h O η 1 c e) (hq1 : Pair74 h O η 1 q Q) :
    Pair74 h O η 1 (636*c*p*r^4-42*c*p*r^3-2290*c*p*r^2-1414*c*p*r
    +198*c*p-126*c*q*r^4-429*c*q*r^3-579*c*q*r^2
    -375*c*q*r-99*c*q-288*c*r^5-1188*c*r^4)
      (-126*Q*c*r^4-429*Q*c*r^3-579*Q*c*r^2-375*Q*c*r
    -99*Q*c+5088*c^2*p*r^4-252*c^2*p*r^3-9160*c^2*p*r^2
    -2828*c^2*p*r-1008*c^2*q*r^4-2574*c^2*q*r^3-2316*c^2*q*r^2
    -750*c^2*q*r-2880*c^2*r^5-9504*c^2*r^4-5088*c*p^2*r^4
    +252*c*p^2*r^3+9160*c*p^2*r^2+2828*c*p^2*r+1008*c*p*q*r^4
    +2574*c*p*q*r^3+2316*c*p*q*r^2+750*c*p*q*r+2880*c*p*r^5
    +9504*c*p*r^4+636*c*q*r^4-42*c*q*r^3-2290*c*q*r^2
    -1414*c*q*r+198*c*q+636*e*p*r^4-42*e*p*r^3
    -2290*e*p*r^2-1414*e*p*r+198*e*p-126*e*q*r^4
    -429*e*q*r^3-579*e*q*r^2-375*e*q*r-99*e*q
    -288*e*r^5-1188*e*r^4) := by
  have num (n:ℕ) : Pair74 h O η 1 (n:ResidueField O) 0 := by
    simpa only [map_natCast] using Pair74.cst (h:=h) (η:=η) co (n:ℂ)
  have hr2 := hr1.times hr1
  have hr3 := hr1.times hr2
  have hr4 := hr2.times hr2
  have hr5 := hr2.times hr3
  have d := ((((((num 636).times hr4).times (hp1.times hc1)).add ((negPair74 (((num 42).times hr3).times (hp1.times hc1))).add (negPair74 (((num 2290).times hr2).times (hp1.times hc1))))).add ((negPair74 (((num 1414).times hr1).times (hp1.times hc1))).add (((num 198).times (hp1.times hc1)).add (negPair74 (((num 126).times hr4).times (hc1.times hq1)))))).add (((negPair74 (((num 429).times hr3).times (hc1.times hq1))).add ((negPair74 (((num 579).times hr2).times (hc1.times hq1))).add (negPair74 (((num 375).times hr1).times (hc1.times hq1))))).add ((negPair74 ((num 99).times (hc1.times hq1))).add ((negPair74 ((num 288).times (hr5.times hc1))).add (negPair74 ((num 1188).times (hr4.times hc1)))))))
  simp only [Nat.cast_one,Nat.cast_ofNat] at d
  convert d using 1 <;> ring

private theorem group26LogW1e (co : ConstantsIn O)
    (hr1 : Pair74 h O η 1 r (2*r*(c-p))) (hp1 : Pair74 h O η 1 p q)
    (hc1 : Pair74 h O η 1 c e) (hq1 : Pair74 h O η 1 q Q) :
    Pair74 h O η 1 (-1084*c*r^3+244*c*r^2+428*c*r-144*p^5*r^2
    -928*p^5*r-1144*p^5+432*p^4*r^3+2312*p^4*r^2
    +4701*p^4*r+2981*p^4-72*p^3*q*r^2-468*p^3*q*r)
      (-72*Q*p^3*r^2-468*Q*p^3*r-6504*c^2*r^3+976*c^2*r^2
    +856*c^2*r-576*c*p^5*r^2-1856*c*p^5*r+2592*c*p^4*r^3
    +9248*c*p^4*r^2+9402*c*p^4*r-288*c*p^3*q*r^2-936*c*p^3*q*r
    +6504*c*p*r^3-976*c*p*r^2-856*c*p*r-1084*e*r^3
    +244*e*r^2+428*e*r+576*p^6*r^2+1856*p^6*r
    -2592*p^5*r^3-9248*p^5*r^2-9402*p^5*r-432*p^4*q*r^2
    -3704*p^4*q*r-5720*p^4*q+1728*p^3*q*r^3+9248*p^3*q*r^2
    +18804*p^3*q*r+11924*p^3*q-216*p^2*q^2*r^2-1404*p^2*q^2*r) := by
  have num (n:ℕ) : Pair74 h O η 1 (n:ResidueField O) 0 := by
    simpa only [map_natCast] using Pair74.cst (h:=h) (η:=η) co (n:ℂ)
  have hr2 := hr1.times hr1
  have hr3 := hr1.times hr2
  have hp2 := hp1.times hp1
  have hp3 := hp1.times hp2
  have hp4 := hp2.times hp2
  have hp5 := hp2.times hp3
  have d := ((((negPair74 ((num 1084).times (hr3.times hc1))).add (((num 244).times (hr2.times hc1)).add ((num 428).times (hr1.times hc1)))).add ((negPair74 ((num 144).times (hr2.times hp5))).add ((negPair74 ((num 928).times (hr1.times hp5))).add (negPair74 ((num 1144).times hp5))))).add ((((num 432).times (hr3.times hp4)).add (((num 2312).times (hr2.times hp4)).add ((num 4701).times (hr1.times hp4)))).add (((num 2981).times hp4).add ((negPair74 (((num 72).times hr2).times (hp3.times hq1))).add (negPair74 (((num 468).times hr1).times (hp3.times hq1)))))))
  simp only [Nat.cast_one,Nat.cast_ofNat] at d
  convert d using 1 <;> ring

private theorem group27LogW1e (co : ConstantsIn O)
    (hr1 : Pair74 h O η 1 r (2*r*(c-p))) (hp1 : Pair74 h O η 1 p q)
    (hc1 : Pair74 h O η 1 c e) (hq1 : Pair74 h O η 1 q Q) :
    Pair74 h O η 1 (-556*p^3*q-36*p^3*r^4-138*p^3*r^3+1075*p^3*r^2
    +768*p^3*r-89*p^3+216*p^2*q*r^3+964*p^2*q*r^2
    +1560*p^2*q*r+812*p^2*q+920*p^2*r^4+2804*p^2*r^3)
      (-556*Q*p^3+216*Q*p^2*r^3+964*Q*p^2*r^2+1560*Q*p^2*r
    +812*Q*p^2-288*c*p^3*r^4-828*c*p^3*r^3+4300*c*p^3*r^2
    +1536*c*p^3*r+1296*c*p^2*q*r^3+3856*c*p^2*q*r^2+3120*c*p^2*q*r
    +7360*c*p^2*r^4+16824*c*p^2*r^3+288*p^4*r^4+828*p^4*r^3
    -4300*p^4*r^2-1536*p^4*r-1296*p^3*q*r^3-3856*p^3*q*r^2
    -3120*p^3*q*r-7360*p^3*r^4-16824*p^3*r^3-1668*p^2*q^2
    -108*p^2*q*r^4-414*p^2*q*r^3+3225*p^2*q*r^2+2304*p^2*q*r
    -267*p^2*q+432*p*q^2*r^3+1928*p*q^2*r^2+3120*p*q^2*r
    +1624*p*q^2+1840*p*q*r^4+5608*p*q*r^3) := by
  have num (n:ℕ) : Pair74 h O η 1 (n:ResidueField O) 0 := by
    simpa only [map_natCast] using Pair74.cst (h:=h) (η:=η) co (n:ℂ)
  have hr2 := hr1.times hr1
  have hr3 := hr1.times hr2
  have hr4 := hr2.times hr2
  have hp2 := hp1.times hp1
  have hp3 := hp1.times hp2
  have d := ((((negPair74 ((num 556).times (hp3.times hq1))).add ((negPair74 ((num 36).times (hr4.times hp3))).add (negPair74 ((num 138).times (hr3.times hp3))))).add (((num 1075).times (hr2.times hp3)).add (((num 768).times (hr1.times hp3)).add (negPair74 ((num 89).times hp3))))).add (((((num 216).times hr3).times (hp2.times hq1)).add ((((num 964).times hr2).times (hp2.times hq1)).add (((num 1560).times hr1).times (hp2.times hq1)))).add (((num 812).times (hp2.times hq1)).add (((num 920).times (hr4.times hp2)).add ((num 2804).times (hr3.times hp2))))))
  simp only [Nat.cast_one,Nat.cast_ofNat] at d
  convert d using 1 <;> ring

private theorem group28LogW1e (co : ConstantsIn O)
    (hr1 : Pair74 h O η 1 r (2*r*(c-p))) (hp1 : Pair74 h O η 1 p q)
    (hc1 : Pair74 h O η 1 c e) (hq1 : Pair74 h O η 1 q Q) :
    Pair74 h O η 1 (1120*p^2*r^2-2740*p^2*r-1976*p^2-18*p*q*r^4
    -16*p*q*r^3+108*p*q*r^2+192*p*q*r+86*p*q
    -48*p*r^5+158*p*r^4+72*p*r^3-460*p*r^2)
      (-18*Q*p*r^4-16*Q*p*r^3+108*Q*p*r^2+192*Q*p*r
    +86*Q*p+4480*c*p^2*r^2-5480*c*p^2*r-144*c*p*q*r^4
    -96*c*p*q*r^3+432*c*p*q*r^2+384*c*p*q*r-480*c*p*r^5
    +1264*c*p*r^4+432*c*p*r^3-1840*c*p*r^2-4480*p^3*r^2
    +5480*p^3*r+144*p^2*q*r^4+96*p^2*q*r^3-432*p^2*q*r^2
    -384*p^2*q*r+480*p^2*r^5-1264*p^2*r^4-432*p^2*r^3
    +1840*p^2*r^2+2240*p*q*r^2-5480*p*q*r-3952*p*q
    -18*q^2*r^4-16*q^2*r^3+108*q^2*r^2+192*q^2*r
    +86*q^2-48*q*r^5+158*q*r^4+72*q*r^3
    -460*q*r^2) := by
  have num (n:ℕ) : Pair74 h O η 1 (n:ResidueField O) 0 := by
    simpa only [map_natCast] using Pair74.cst (h:=h) (η:=η) co (n:ℂ)
  have hr2 := hr1.times hr1
  have hr3 := hr1.times hr2
  have hr4 := hr2.times hr2
  have hr5 := hr2.times hr3
  have hp2 := hp1.times hp1
  have d := (((((num 1120).times (hr2.times hp2)).add ((negPair74 ((num 2740).times (hr1.times hp2))).add (negPair74 ((num 1976).times hp2)))).add ((negPair74 (((num 18).times hr4).times (hp1.times hq1))).add ((negPair74 (((num 16).times hr3).times (hp1.times hq1))).add (((num 108).times hr2).times (hp1.times hq1))))).add (((((num 192).times hr1).times (hp1.times hq1)).add (((num 86).times (hp1.times hq1)).add (negPair74 ((num 48).times (hr5.times hp1))))).add (((num 158).times (hr4.times hp1)).add (((num 72).times (hr3.times hp1)).add (negPair74 ((num 460).times (hr2.times hp1)))))))
  simp only [Nat.cast_one,Nat.cast_ofNat] at d
  convert d using 1 <;> ring

private theorem group29LogW1e (co : ConstantsIn O)
    (hr1 : Pair74 h O η 1 r (2*r*(c-p))) (hp1 : Pair74 h O η 1 p q)
    (hc1 : Pair74 h O η 1 c e) (hq1 : Pair74 h O η 1 q Q) :
    Pair74 h O η 1 (-264*p*r+62*p+374*q*r^4+844*q*r^3
    +288*q*r^2-460*q*r-278*q+192*r^5
    +200*r^4-368*r^3-384*r^2+176*r)
      (374*Q*r^4+844*Q*r^3+288*Q*r^2-460*Q*r
    -278*Q-528*c*p*r+2992*c*q*r^4+5064*c*q*r^3
    +1152*c*q*r^2-920*c*q*r+1920*c*r^5+1600*c*r^4
    -2208*c*r^3-1536*c*r^2+352*c*r+528*p^2*r
    -2992*p*q*r^4-5064*p*q*r^3-1152*p*q*r^2+920*p*q*r
    -1920*p*r^5-1600*p*r^4+2208*p*r^3+1536*p*r^2
    -352*p*r-264*q*r+62*q) := by
  have num (n:ℕ) : Pair74 h O η 1 (n:ResidueField O) 0 := by
    simpa only [map_natCast] using Pair74.cst (h:=h) (η:=η) co (n:ℂ)
  have hr2 := hr1.times hr1
  have hr3 := hr1.times hr2
  have hr4 := hr2.times hr2
  have hr5 := hr2.times hr3
  have d := ((((negPair74 ((num 264).times (hr1.times hp1))).add (((num 62).times hp1).add ((num 374).times (hr4.times hq1)))).add (((num 844).times (hr3.times hq1)).add (((num 288).times (hr2.times hq1)).add (negPair74 ((num 460).times (hr1.times hq1)))))).add (((negPair74 ((num 278).times hq1)).add (((num 192).times hr5).add ((num 200).times hr4))).add ((negPair74 ((num 368).times hr3)).add ((negPair74 ((num 384).times hr2)).add ((num 176).times hr1)))))
  simp only [Nat.cast_one,Nat.cast_ofNat] at d
  convert d using 1 <;> ring

private theorem group210LogW1e (co : ConstantsIn O)
    (hr1 : Pair74 h O η 1 r (2*r*(c-p))) (hp1 : Pair74 h O η 1 p q)
    (hc1 : Pair74 h O η 1 c e) (hq1 : Pair74 h O η 1 q Q) :
    Pair74 h O η 1 (184)
      (0) := by
  have num (n:ℕ) : Pair74 h O η 1 (n:ResidueField O) 0 := by
    simpa only [map_natCast] using Pair74.cst (h:=h) (η:=η) co (n:ℂ)
  have d := (num 184)
  simp only [Nat.cast_one,Nat.cast_ofNat] at d
  convert d using 1 <;> ring

theorem d2LogW1e (co : ConstantsIn O)
    (hr1 : Pair74 h O η 1 r (2*r*(c-p))) (hp1 : Pair74 h O η 1 p q)
    (hc1 : Pair74 h O η 1 c e) (hq1 : Pair74 h O η 1 q Q)
    (g : LogW1e h O η) (obs : row2W2d r p c q=0) :
    derivative2W2d r p c q e Q=0 := by
  have w := ((((group20LogW1e co hr1 hp1 hc1 hq1).add (group21LogW1e co hr1 hp1 hc1 hq1)).add ((group22LogW1e co hr1 hp1 hc1 hq1).add ((group23LogW1e co hr1 hp1 hc1 hq1).add (group24LogW1e co hr1 hp1 hc1 hq1)))).add (((group25LogW1e co hr1 hp1 hc1 hq1).add ((group26LogW1e co hr1 hp1 hc1 hq1).add (group27LogW1e co hr1 hp1 hc1 hq1))).add ((group28LogW1e co hr1 hp1 hc1 hq1).add ((group29LogW1e co hr1 hp1 hc1 hq1).add (group210LogW1e co hr1 hp1 hc1 hq1)))))
  unfold row2W2d at obs
  have val := w.zeroLogW1e g (by linear_combination obs)
  unfold derivative2W2d
  linear_combination val

end QSR.Integration.Ord.AxisField.Lower
