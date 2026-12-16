import ExpandDeepW0m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3800000000
set_option maxRecDepth 300000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {R : ResidueField O}

theorem valueW0m (r : Remaining) (g : PeakDataW0l h O η R)
    {C : ℂ} (sq : C^2= -4*(m.a:ℂ)^2)
    (hZ : Reduces O (η*V76 h) (putConstant g.co C*(R+1)))
    {T : ResidueField O} {d0 d1 d2 d3 : K}
    (dd0 : Reduces O d0 T)
    (dd1 : Reduces O d1 ((2-R)*T))
    (dd2 : Reduces O d2 (2*(2-R)*T))
    (dd3 : Reduces O d3 (2*(2-R)*(2+R)*T)) :
    let a := putConstant g.co (m.a:ℂ)
    let K₀ := putConstant g.co (coefficientW0l m r)
    let A := putConstant g.co C
    Reduces O (gCoreW0m (realInclusion m.a) (q68 h) (realInclusion m.lam) (η*W h)
        (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 2))
        (η*X h) (η^2*δ (X h)) (η^3*δ (δ (X h))) (η*V76 h)
        (η^2*δ (V76 h)) (η^3*δ (δ (V76 h))) +
      linearW0m (realInclusion m.a) (algebraMap ℂ K C) (η*W h) (η*X h)
        (η^2*δ (X h)) (η^3*δ (δ (X h))) (η^4*δ (δ (δ (X h)))) d0 d1 d2 d3)
      (4*R*a^2*((22*R^4+978*R^3+2732*R^2+2768*R+992)*A*T +
        (31*R^3+61*R^2+38*R)*K₀ + (120*R^3+716*R^2+1028*R+496)*a^2)) := by
  have co := g.co
  letI : CharZero (ResidueField O) := co.characteristic
  have da : Reduces O (realInclusion m.a) _ := co.specialize (m.a:ℂ)
  have dc : Reduces O (q68 h) _ := da.mul (co.specialize (m.b:ℂ))
  have dl : Reduces O (realInclusion m.lam) _ := co.specialize (m.lam:ℂ)
  have dp6 : Reduces O (realInclusion (r.p₂ 0)) _ := co.specialize (r.p₂ 0:ℂ)
  have dp8 : Reduces O (realInclusion (r.p₂ 2)) _ := co.specialize (r.p₂ 2:ℂ)
  have dC := co.specialize C
  have dB := g.bw
  have dX : Reduces O (η*X h) 1 := by rw [g.one];exact Reduces.one O
  obtain ⟨dE,dF⟩ := xjetsW1i h g.still g.me g.ne g.one g.de
  have dG := xthirdW0l g.toClockW0j
  have dZ := hZ
  have dp : Reduces O (η*δ η/η) (-R) := by rw [mul_div_cancel_left₀ _ g.ne];exact g.de
  obtain ⟨dM,dJ⟩ := jet2W1i h g.still g.me g.ne g.me g.ne vmemW1i g.de dp dZ
  rw [←_root_.sq] at dM
  rw [←pow_succ'] at dJ
  have c16 : Reduces O 16 16 := by simpa only [map_ofNat] using co.specialize (16:ℂ)
  have c32 : Reduces O 32 32 := by simpa only [map_ofNat] using co.specialize (32:ℂ)
  have c36 : Reduces O 36 36 := by simpa only [map_ofNat] using co.specialize (36:ℂ)
  have c40 : Reduces O 40 40 := by simpa only [map_ofNat] using co.specialize (40:ℂ)
  have c48 : Reduces O 48 48 := by simpa only [map_ofNat] using co.specialize (48:ℂ)
  have c60 : Reduces O 60 60 := by simpa only [map_ofNat] using co.specialize (60:ℂ)
  have c72 : Reduces O 72 72 := by simpa only [map_ofNat] using co.specialize (72:ℂ)
  have c76 : Reduces O 76 76 := by simpa only [map_ofNat] using co.specialize (76:ℂ)
  have c96 : Reduces O 96 96 := by simpa only [map_ofNat] using co.specialize (96:ℂ)
  have c120 : Reduces O 120 120 := by simpa only [map_ofNat] using co.specialize (120:ℂ)
  have c132 : Reduces O 132 132 := by simpa only [map_ofNat] using co.specialize (132:ℂ)
  have c144 : Reduces O 144 144 := by simpa only [map_ofNat] using co.specialize (144:ℂ)
  have c152 : Reduces O 152 152 := by simpa only [map_ofNat] using co.specialize (152:ℂ)
  have c192 : Reduces O 192 192 := by simpa only [map_ofNat] using co.specialize (192:ℂ)
  have c224 : Reduces O 224 224 := by simpa only [map_ofNat] using co.specialize (224:ℂ)
  have c240 : Reduces O 240 240 := by simpa only [map_ofNat] using co.specialize (240:ℂ)
  have c252 : Reduces O 252 252 := by simpa only [map_ofNat] using co.specialize (252:ℂ)
  have c288 : Reduces O 288 288 := by simpa only [map_ofNat] using co.specialize (288:ℂ)
  have c300 : Reduces O 300 300 := by simpa only [map_ofNat] using co.specialize (300:ℂ)
  have c304 : Reduces O 304 304 := by simpa only [map_ofNat] using co.specialize (304:ℂ)
  have c312 : Reduces O 312 312 := by simpa only [map_ofNat] using co.specialize (312:ℂ)
  have c408 : Reduces O 408 408 := by simpa only [map_ofNat] using co.specialize (408:ℂ)
  have c416 : Reduces O 416 416 := by simpa only [map_ofNat] using co.specialize (416:ℂ)
  have c432 : Reduces O 432 432 := by simpa only [map_ofNat] using co.specialize (432:ℂ)
  have c444 : Reduces O 444 444 := by simpa only [map_ofNat] using co.specialize (444:ℂ)
  have c456 : Reduces O 456 456 := by simpa only [map_ofNat] using co.specialize (456:ℂ)
  have c480 : Reduces O 480 480 := by simpa only [map_ofNat] using co.specialize (480:ℂ)
  have c516 : Reduces O 516 516 := by simpa only [map_ofNat] using co.specialize (516:ℂ)
  have c544 : Reduces O 544 544 := by simpa only [map_ofNat] using co.specialize (544:ℂ)
  have c560 : Reduces O 560 560 := by simpa only [map_ofNat] using co.specialize (560:ℂ)
  have c576 : Reduces O 576 576 := by simpa only [map_ofNat] using co.specialize (576:ℂ)
  have c624 : Reduces O 624 624 := by simpa only [map_ofNat] using co.specialize (624:ℂ)
  have c636 : Reduces O 636 636 := by simpa only [map_ofNat] using co.specialize (636:ℂ)
  have c680 : Reduces O 680 680 := by simpa only [map_ofNat] using co.specialize (680:ℂ)
  have c768 : Reduces O 768 768 := by simpa only [map_ofNat] using co.specialize (768:ℂ)
  have c792 : Reduces O 792 792 := by simpa only [map_ofNat] using co.specialize (792:ℂ)
  have c912 : Reduces O 912 912 := by simpa only [map_ofNat] using co.specialize (912:ℂ)
  have c928 : Reduces O 928 928 := by simpa only [map_ofNat] using co.specialize (928:ℂ)
  have c960 : Reduces O 960 960 := by simpa only [map_ofNat] using co.specialize (960:ℂ)
  have c976 : Reduces O 976 976 := by simpa only [map_ofNat] using co.specialize (976:ℂ)
  have c1096 : Reduces O 1096 1096 := by simpa only [map_ofNat] using co.specialize (1096:ℂ)
  have c1184 : Reduces O 1184 1184 := by simpa only [map_ofNat] using co.specialize (1184:ℂ)
  have c1200 : Reduces O 1200 1200 := by simpa only [map_ofNat] using co.specialize (1200:ℂ)
  have c1232 : Reduces O 1232 1232 := by simpa only [map_ofNat] using co.specialize (1232:ℂ)
  have c1288 : Reduces O 1288 1288 := by simpa only [map_ofNat] using co.specialize (1288:ℂ)
  have c1312 : Reduces O 1312 1312 := by simpa only [map_ofNat] using co.specialize (1312:ℂ)
  have c1520 : Reduces O 1520 1520 := by simpa only [map_ofNat] using co.specialize (1520:ℂ)
  have c1536 : Reduces O 1536 1536 := by simpa only [map_ofNat] using co.specialize (1536:ℂ)
  have c1576 : Reduces O 1576 1576 := by simpa only [map_ofNat] using co.specialize (1576:ℂ)
  have c1584 : Reduces O 1584 1584 := by simpa only [map_ofNat] using co.specialize (1584:ℂ)
  have c1664 : Reduces O 1664 1664 := by simpa only [map_ofNat] using co.specialize (1664:ℂ)
  have c1920 : Reduces O 1920 1920 := by simpa only [map_ofNat] using co.specialize (1920:ℂ)
  have c1984 : Reduces O 1984 1984 := by simpa only [map_ofNat] using co.specialize (1984:ℂ)
  have c2056 : Reduces O 2056 2056 := by simpa only [map_ofNat] using co.specialize (2056:ℂ)
  have c2080 : Reduces O 2080 2080 := by simpa only [map_ofNat] using co.specialize (2080:ℂ)
  have c2464 : Reduces O 2464 2464 := by simpa only [map_ofNat] using co.specialize (2464:ℂ)
  have c2512 : Reduces O 2512 2512 := by simpa only [map_ofNat] using co.specialize (2512:ℂ)
  have c2720 : Reduces O 2720 2720 := by simpa only [map_ofNat] using co.specialize (2720:ℂ)
  have c2736 : Reduces O 2736 2736 := by simpa only [map_ofNat] using co.specialize (2736:ℂ)
  have c3264 : Reduces O 3264 3264 := by simpa only [map_ofNat] using co.specialize (3264:ℂ)
  have c3744 : Reduces O 3744 3744 := by simpa only [map_ofNat] using co.specialize (3744:ℂ)
  have c4280 : Reduces O 4280 4280 := by simpa only [map_ofNat] using co.specialize (4280:ℂ)
  have c4304 : Reduces O 4304 4304 := by simpa only [map_ofNat] using co.specialize (4304:ℂ)
  have c4640 : Reduces O 4640 4640 := by simpa only [map_ofNat] using co.specialize (4640:ℂ)
  have c5184 : Reduces O 5184 5184 := by simpa only [map_ofNat] using co.specialize (5184:ℂ)
  have c5456 : Reduces O 5456 5456 := by simpa only [map_ofNat] using co.specialize (5456:ℂ)
  have c5472 : Reduces O 5472 5472 := by simpa only [map_ofNat] using co.specialize (5472:ℂ)
  have c6696 : Reduces O 6696 6696 := by simpa only [map_ofNat] using co.specialize (6696:ℂ)
  have c8416 : Reduces O 8416 8416 := by simpa only [map_ofNat] using co.specialize (8416:ℂ)
  have c8720 : Reduces O 8720 8720 := by simpa only [map_ofNat] using co.specialize (8720:ℂ)
  have c12176 : Reduces O 12176 12176 := by simpa only [map_ofNat] using co.specialize (12176:ℂ)
  have c13440 : Reduces O 13440 13440 := by simpa only [map_ofNat] using co.specialize (13440:ℂ)
  have c13488 : Reduces O 13488 13488 := by simpa only [map_ofNat] using co.specialize (13488:ℂ)
  have c15264 : Reduces O 15264 15264 := by simpa only [map_ofNat] using co.specialize (15264:ℂ)
  have face := ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((c480.neg).mul (da.pow 4)).mul (dE.pow 2)).mul dp6).add ((c912.mul (da.pow 4)).mul (dE.pow 2))).add ((((c768.mul (da.pow 4)).mul dE).mul dp6).mul (dB.pow 2))).sub (((((c2736.mul (da.pow 4)).mul dE).mul dp6).mul dB).mul dX)).add ((((c960.mul (da.pow 4)).mul dE).mul dp6).mul (dX.pow 2))).add (((c224.mul (da.pow 4)).mul dE).mul (dB.pow 2))).add ((((c2720.mul (da.pow 4)).mul dE).mul dB).mul dX)).sub (((c560.mul (da.pow 4)).mul dE).mul (dX.pow 2))).add ((((c480.mul (da.pow 4)).mul dF).mul dp6).mul dB)).sub ((((c480.mul (da.pow 4)).mul dF).mul dp6).mul dX)).sub (((c960.mul (da.pow 4)).mul dF).mul dB)).add (((c1232.mul (da.pow 4)).mul dF).mul dX)).add (((c304.mul (da.pow 4)).mul dp6).mul (dB.pow 4))).sub ((((c1984.mul (da.pow 4)).mul dp6).mul (dB.pow 3)).mul dX)).add ((((c1520.mul (da.pow 4)).mul dp6).mul (dB.pow 2)).mul (dX.pow 2))).sub ((((c240.mul (da.pow 4)).mul dp6).mul dB).mul (dX.pow 3))).add ((c976.mul (da.pow 4)).mul (dB.pow 4))).add (((c1664.mul (da.pow 4)).mul (dB.pow 3)).mul dX)).sub (((c2464.mul (da.pow 4)).mul (dB.pow 2)).mul (dX.pow 2))).add (((c432.mul (da.pow 4)).mul dB).mul (dX.pow 3))).add ((c192.mul (da.pow 4)).mul (dX.pow 4))).sub (((((c132.mul (da.pow 3)).mul dc).mul dE).mul dl).mul (dB.pow 2))).add ((((((c144.mul (da.pow 3)).mul dc).mul dE).mul dl).mul dB).mul dX)).sub ((((c76.mul (da.pow 3)).mul dc).mul dl).mul (dB.pow 4))).add (((((c16.mul (da.pow 3)).mul dc).mul dl).mul (dB.pow 3)).mul dX)).add (((((c40.mul (da.pow 3)).mul dc).mul dl).mul (dB.pow 2)).mul (dX.pow 2))).add ((((c288.mul (da.pow 2)).mul dc).mul (dE.pow 2)).mul dp8)).sub (((((c408.mul (da.pow 2)).mul dc).mul dE).mul dp8).mul (dB.pow 2))).add ((((((c1584.mul (da.pow 2)).mul dc).mul dE).mul dp8).mul dB).mul dX)).sub (((((c576.mul (da.pow 2)).mul dc).mul dE).mul dp8).mul (dX.pow 2))).sub (((((c288.mul (da.pow 2)).mul dc).mul dF).mul dp8).mul dB)).add (((((c288.mul (da.pow 2)).mul dc).mul dF).mul dp8).mul dX)).sub ((((c152.mul (da.pow 2)).mul dc).mul dp8).mul (dB.pow 4))).add (((((c1184.mul (da.pow 2)).mul dc).mul dp8).mul (dB.pow 3)).mul dX)).sub (((((c928.mul (da.pow 2)).mul dc).mul dp8).mul (dB.pow 2)).mul (dX.pow 2))).add (((((c144.mul (da.pow 2)).mul dc).mul dp8).mul dB).mul (dX.pow 3))).add (((c132.mul (da.pow 2)).mul dE).mul (dZ.pow 2))).sub (((c120.mul (da.pow 2)).mul (dM.pow 2)).mul dp6)).add ((c288.mul (da.pow 2)).mul (dM.pow 2))).sub (((((c444.mul (da.pow 2)).mul dM).mul dp6).mul dZ).mul dB)).add (((((c240.mul (da.pow 2)).mul dM).mul dp6).mul dZ).mul dX)).add ((((c636.mul (da.pow 2)).mul dM).mul dZ).mul dB)).sub ((((c456.mul (da.pow 2)).mul dM).mul dZ).mul dX)).sub ((((c120.mul (da.pow 2)).mul dp6).mul dJ).mul dZ)).sub ((((c132.mul (da.pow 2)).mul dp6).mul (dZ.pow 2)).mul (dB.pow 2))).sub (((((c60.mul (da.pow 2)).mul dp6).mul (dZ.pow 2)).mul dB).mul dX)).add (((c300.mul (da.pow 2)).mul dJ).mul dZ)).sub (((c252.mul (da.pow 2)).mul (dZ.pow 2)).mul (dB.pow 2))).add ((((c516.mul (da.pow 2)).mul (dZ.pow 2)).mul dB).mul dX)).add (((c48.mul (da.pow 2)).mul (dZ.pow 2)).mul (dX.pow 2))).add ((((((c36.mul da).mul dc).mul dl).mul dM).mul dZ).mul dB)).add (((((c48.mul da).mul dc).mul dl).mul (dZ.pow 2)).mul (dB.pow 2))).add (((c72.mul dc).mul (dM.pow 2)).mul dp8)).add (((((c252.mul dc).mul dM).mul dp8).mul dZ).mul dB)).sub (((((c144.mul dc).mul dM).mul dp8).mul dZ).mul dX)).add ((((c72.mul dc).mul dp8).mul dJ).mul dZ)).add ((((c60.mul dc).mul dp8).mul (dZ.pow 2)).mul (dB.pow 2))).add (((((c36.mul dc).mul dp8).mul (dZ.pow 2)).mul dB).mul dX)).add ((((((((((((((((((((((((((((((((((((((((((((c1200.mul (dB.pow 5)).mul dC).mul (da.pow 2)).mul dd0).add (((((c8416.mul (dB.pow 4)).mul dC).mul dX).mul (da.pow 2)).mul dd0)).sub ((((c1288.mul (dB.pow 4)).mul dC).mul (da.pow 2)).mul dd1)).sub (((((c1576.mul (dB.pow 3)).mul dC).mul dE).mul (da.pow 2)).mul dd0)).sub (((((c8720.mul (dB.pow 3)).mul dC).mul (dX.pow 2)).mul (da.pow 2)).mul dd0)).sub (((((c4640.mul (dB.pow 3)).mul dC).mul dX).mul (da.pow 2)).mul dd1)).add ((((c1096.mul (dB.pow 3)).mul dC).mul (da.pow 2)).mul dd2)).add ((((((c13440.mul (dB.pow 2)).mul dC).mul dE).mul dX).mul (da.pow 2)).mul dd0)).sub (((((c4304.mul (dB.pow 2)).mul dC).mul dE).mul (da.pow 2)).mul dd1)).sub (((((c2056.mul (dB.pow 2)).mul dC).mul dF).mul (da.pow 2)).mul dd0)).sub (((((c1920.mul (dB.pow 2)).mul dC).mul (dX.pow 3)).mul (da.pow 2)).mul dd0)).add (((((c13488.mul (dB.pow 2)).mul dC).mul (dX.pow 2)).mul (da.pow 2)).mul dd1)).sub (((((c4280.mul (dB.pow 2)).mul dC).mul dX).mul (da.pow 2)).mul dd2)).add ((((c312.mul (dB.pow 2)).mul dC).mul (da.pow 2)).mul dd3)).add (((((c792.mul dB).mul dC).mul (dE.pow 2)).mul (da.pow 2)).mul dd0)).sub ((((((c15264.mul dB).mul dC).mul dE).mul (dX.pow 2)).mul (da.pow 2)).mul dd0)).add ((((((c6696.mul dB).mul dC).mul dE).mul dX).mul (da.pow 2)).mul dd1)).sub (((((c240.mul dB).mul dC).mul dE).mul (da.pow 2)).mul dd2)).add ((((((c2512.mul dB).mul dC).mul dF).mul dX).mul (da.pow 2)).mul dd0)).add (((((c192.mul dB).mul dC).mul dF).mul (da.pow 2)).mul dd1)).add (((((c120.mul dB).mul dC).mul dG).mul (da.pow 2)).mul dd0)).add (((((c5472.mul dB).mul dC).mul (dX.pow 4)).mul (da.pow 2)).mul dd0)).sub (((((c12176.mul dB).mul dC).mul (dX.pow 3)).mul (da.pow 2)).mul dd1)).add (((((c5456.mul dB).mul dC).mul (dX.pow 2)).mul (da.pow 2)).mul dd2)).sub (((((c680.mul dB).mul dC).mul dX).mul (da.pow 2)).mul dd3)).sub (((((c544.mul dC).mul (dE.pow 2)).mul dX).mul (da.pow 2)).mul dd0)).sub ((((c480.mul dC).mul (dE.pow 2)).mul (da.pow 2)).mul dd1)).sub (((((c624.mul dC).mul dE).mul dF).mul (da.pow 2)).mul dd0)).add (((((c5184.mul dC).mul dE).mul (dX.pow 3)).mul (da.pow 2)).mul dd0)).sub (((((c3744.mul dC).mul dE).mul (dX.pow 2)).mul (da.pow 2)).mul dd1)).add (((((c624.mul dC).mul dE).mul dX).mul (da.pow 2)).mul dd2)).add ((((c48.mul dC).mul dE).mul (da.pow 2)).mul dd3)).sub (((((c1312.mul dC).mul dF).mul (dX.pow 2)).mul (da.pow 2)).mul dd0)).add (((((c192.mul dC).mul dF).mul dX).mul (da.pow 2)).mul dd1)).add ((((c96.mul dC).mul dF).mul (da.pow 2)).mul dd2)).add (((((c32.mul dC).mul dG).mul dX).mul (da.pow 2)).mul dd0)).add ((((c48.mul dC).mul dG).mul (da.pow 2)).mul dd1)).sub ((((c1536.mul dC).mul (dX.pow 5)).mul (da.pow 2)).mul dd0)).add ((((c3264.mul dC).mul (dX.pow 4)).mul (da.pow 2)).mul dd1)).sub ((((c2080.mul dC).mul (dX.pow 3)).mul (da.pow 2)).mul dd2)).add ((((c416.mul dC).mul (dX.pow 2)).mul (da.pow 2)).mul dd3)))
  dsimp only [coefficientW0l]
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat]
  have rel : (putConstant co C)^2 = -4*(putConstant co (m.a:ℂ))^2 := by
    rw [←map_pow,sq,map_mul,map_neg,map_ofNat,map_pow]
  let A := putConstant co C
  let a := putConstant co (m.a:ℂ)
  let c := putConstant co (m.a:ℂ)*putConstant co (m.b:ℂ)
  let l := putConstant co (m.lam:ℂ)
  let p6 := putConstant co (r.p₂ 0:ℂ)
  let p8 := putConstant co (r.p₂ 2:ℂ)
  convert face using 1
  linear_combination -(-48*R^4*a^2*p6 + 12*R^4*a*c*l + 24*R^4*c*p8 + 204*R^3*a^2*p6 - 840*R^3*a^2 + 24*R^3*a*c*l - 132*R^3*c*p8 + 552*R^2*a^2*p6 - 1632*R^2*a^2 + 12*R^2*a*c*l - 336*R^2*c*p8 + 300*R*a^2*p6 - 744*R*a^2 - 180*R*c*p8 + 48*a^2)*rel

end QSR.Integration.Ord.AxisField.Lower
