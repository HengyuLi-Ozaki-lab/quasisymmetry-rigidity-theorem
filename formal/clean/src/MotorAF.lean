import MultAF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CrossAF
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ : K} {co : ConstantsIn O}


theorem linear (co : ConstantsIn O) (g : Tangent69 h O η)
    {A B C D H F G U V : ResidueField O}
    (dA : Pair74 h O η ρ A (-8*A/3 + D))
    (dB : Pair74 h O η ρ B (-A - 2*B/3 + C))
    (dC : Pair74 h O η ρ C (-4*A/3 - 4*C/3 + H))
    (dD : Pair74 h O η ρ D (-8*A/3 - 2*D + F))
    (dH : Pair74 h O η ρ H (-8*A/3 + G - 2*H))
    (dU : Pair74 h O η ρ U (2*U/3))
    (dV : Pair74 h O η ρ V (-2*V/3))
    (r0 : -1404*A + 1160*B + 1740*C + 2106*D - 2610*H + 351*U - 156*V=0)
    (r1 : 12*A + 120*B - 12*C + 72*D + 27*F - 27*G - 72*H + 75*U + 92*V=0)
    (r2 : -693252*A + 3089080*B + 207060*C - 2475954*D + 2535624*F - 2850120*G + 3019770*H + 1421433*U + 1315644*V=0)
    : A=0 ∧ B=0 ∧ C=0 ∧ D=0 ∧ H=0 ∧ F=0 ∧ G=0 ∧ U=0 ∧ V=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have t0 := (((((((negPair74 (dA.num 1404)).add (dB.num 1160)).add (dC.num 1740)).add (dD.num 2106)).add (negPair74 (dH.num 2610))).add (dU.num 351)).add (negPair74 (dV.num 156)))
  simp only [Nat.cast_ofNat,Nat.cast_one] at t0
  have r3 : 2412*A - 1160*B - 1740*C - 8424*D + 3159*F - 3915*G + 10440*H + 351*U + 156*V=0 := by
    have u := t0.zero g (by linear_combination r0)
    linear_combination (3/2) * u
  have k1 : -2239524*A - 1857160*B + 1473780*C - 2228850*D + 1934010*H - 2117583*U - 2911332*V=0 := by
    linear_combination (1)*r2 + (-45240)*r1 + (-416)*r3
  have t1 := (((((((negPair74 (dA.num 2239524)).add (negPair74 (dB.num 1857160))).add (dC.num 1473780)).add (negPair74 (dD.num 2228850))).add (dH.num 1934010)).add (negPair74 (dU.num 2117583))).add (negPair74 (dV.num 2911332)))
  simp only [Nat.cast_ofNat,Nat.cast_one] at t1
  have r4 : 9975636*A + 1857160*B - 5733300*C + 3327264*D - 3343275*F + 2901015*G - 3591360*H - 2117583*U + 2911332*V=0 := by
    have u := t1.zero g (by linear_combination k1)
    linear_combination (3/2) * u
  have k2 : 2717964*A + 6402040*B - 1755660*C + 5524686*D - 5885550*H + 3024333*U + 5127228*V=0 := by
    linear_combination (1/4)*r4 + (96135/2)*r1 + (-585/4)*r3
  have t2 := (((((((dA.num 2717964).add (dB.num 6402040)).add (negPair74 (dC.num 1755660))).add (dD.num 5524686)).add (negPair74 (dH.num 5885550))).add (dU.num 3024333)).add (dV.num 5127228))
  simp only [Nat.cast_ofNat,Nat.cast_one] at t2
  have r5 : -15520140*A - 6402040*B + 13114380*C - 12497112*D + 8287029*F - 8828325*G + 15023160*H + 3024333*U - 5127228*V=0 := by
    have u := t2.zero g (by linear_combination k2)
    linear_combination (3/2) * u
  have k3 : -830208*A - 1347920*B + 709920*C - 938862*D + 983970*H - 581817*U - 1073716*V=0 := by
    linear_combination (1/24)*r5 + (-74385/8)*r1 + (-179/6)*r3
  have t3 := (((((((negPair74 (dA.num 830208)).add (negPair74 (dB.num 1347920))).add (dC.num 709920)).add (negPair74 (dD.num 938862))).add (dH.num 983970)).add (negPair74 (dU.num 581817))).add (negPair74 (dV.num 1073716)))
  simp only [Nat.cast_ofNat,Nat.cast_one] at t3
  have r6 : 3742440*A + 1347920*B - 3441720*C + 1571274*D - 1408293*F + 1475955*G - 1887030*H - 581817*U + 1073716*V=0 := by
    have u := t3.zero g (by linear_combination k3)
    linear_combination (3/2) * u
  have k4 : 743094*A + 1041100*B - 682950*C + 636471*D - 659025*H + 429360*U + 820488*V=0 := by
    linear_combination (1/6)*r6 + (83375/12)*r1 + (179/12)*r3
  have t4 := (((((((dA.num 743094).add (dB.num 1041100)).add (negPair74 (dC.num 682950))).add (dD.num 636471)).add (negPair74 (dH.num 659025))).add (dU.num 429360)).add (dV.num 820488))
  simp only [Nat.cast_ofNat,Nat.cast_one] at t4
  have r7 : -6155820*A - 2082200*B + 5855100*C - 1589544*D + 1909413*F - 1977075*G + 1905300*H + 858720*U - 1640976*V=0 := by
    have u := t4.zero g (by linear_combination k4)
    linear_combination (3) * u
  have k5 : -2364888*A - 3069360*B + 2244600*C - 1724472*D + 1769580*H - 1230419*U - 2399236*V=0 := by
    linear_combination (1/3)*r7 + (-40165/2)*r1 + (-179/6)*r3
  have t5 := (((((((negPair74 (dA.num 2364888)).add (negPair74 (dB.num 3069360))).add (dC.num 2244600)).add (negPair74 (dD.num 1724472))).add (dH.num 1769580)).add (negPair74 (dU.num 1230419))).add (negPair74 (dV.num 2399236)))
  simp only [Nat.cast_ofNat,Nat.cast_one] at t5
  have r8 : 9393960*A + 3069360*B - 9093240*C + 1626084*D - 2586708*F + 2654370*G - 1941840*H - 1230419*U + 2399236*V=0 := by
    have u := t5.zero g (by linear_combination k5)
    linear_combination (3/2) * u
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linear_combination (-1/1008)*r0 + (81121613/3459422736)*r1 + (-1783105649/484319183040)*r3 + (140237/53813242560)*r4 + (-166109/11531409120)*r5 + (-16108949/30269948940)*r6 + (-3454271/5765704560)*r7 + (-2775041/13453310640)*r8
  · linear_combination (-4619/2533440)*r0 + (400486903/54077063040)*r1 + (1/844480)*r2 + (-332668119029/54888218985600)*r3 + (23548597/6098690998400)*r4 + (85975817/18296072995200)*r5 + (-156899867/3430513686600)*r6 + (-1474147/21990472350)*r7 + (-2252421/108905196400)*r8
  · linear_combination (-8389/3800160)*r0 + (2371507480033/101637839983680)*r1 + (1/1266720)*r2 + (-369764563919677/51581203791717600)*r3 + (27627935411/5731244865746400)*r4 + (-21725738569/4912495599211200)*r5 + (-2560306025507/6447650473964700)*r6 + (-46449283681/94471069215600)*r7 + (-167050688583/955207477624400)*r8
  · linear_combination (-1/378)*r0 + (3033197/250078752)*r1 + (62711041/8752756320)*r3 + (-13159/2917585440)*r4 + (-27443/416797920)*r5 + (-1637051/2188189080)*r6 + (-8077/34733160)*r7 + (1198/30391515)*r8
  · linear_combination (-193/45240)*r0 + (332749342801/16939639997280)*r1 + (1/950040)*r2 + (-5614544496811/5731244865746400)*r3 + (12252370421/17193734597239200)*r4 + (-101678258029/2456247799605600)*r5 + (-2344690315391/4298433649309800)*r6 + (-8918725891/47235534607800)*r7 + (17265448643/716405608218300)*r8
  · linear_combination (-1/126)*r0 + (3002077709/31134804624)*r1 + (-679771373/1089718161840)*r3 + (43147/363239387280)*r4 + (-9109811/51891341040)*r5 + (-1128172217/272429540460)*r6 + (-4349396/1081069605)*r7 + (-38683177/30269948940)*r8
  · linear_combination (-15929/1425060)*r0 + (8210351729807/76228379987760)*r1 + (1/475020)*r2 + (-1290764192319241/77371805687576400)*r3 + (89537669213/8596867298619600)*r4 + (-424762653761/3684371699408400)*r5 + (-2186251370483/666998324892900)*r6 + (-59340380746/17713325477925)*r7 + (-2339108245351/2149216824654900)*r8
  · linear_combination (377/16272)*r1 + (-4619/569520)*r3 + (1/189840)*r4 + (1/27120)*r5 + (67/142380)*r6 + (1/3390)*r7 + (1/15820)*r8
  · linear_combination (-377/44352)*r1 + (4619/1552320)*r3 + (-1/517440)*r4 + (1/517440)*r5 + (41/388080)*r6 + (1/10780)*r7 + (1/43120)*r8

end QSR.Integration.Ord.AxisField.Lower.CrossAF
