import FormsGW0m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3800000000
set_option maxRecDepth 300000
attribute [local instance] czW1f

noncomputable def partRight0W0m {L : Type} [Field L] (a C B X E F G I d0 d1 d2 : L) : L :=
  14544*B^4*a^4 + 5916*B^3*C*I*a^2*d0 - 36192*B^3*X*a^4 - 11800*B^2*C*I*X*a^2*d0 - 96*B^2*C*I*a^2*d1 + 33856*B^2*E*a^4 - 4824*B^2*I^2*a^2*d0^2 - 56352*B^2*X^2*a^4 + 8544*B*C*E*I*a^2*d0 - 555*B*C*I^3*d0^3 - 16200*B*C*I*X^2*a^2*d0 + 16760*B*C*I*X*a^2*d1 - 1272*B*C*I*a^2*d2 - 92224*B*E*X*a^4 + 1536*B*F*a^4 + 5728*B*I^2*X*a^2*d0^2 + 1596*B*I^2*a^2*d0*d1 + 146368*B*X^3*a^4 - 13732*C*E*I*X*a^2*d0 + 3096*C*E*I*a^2*d1 + 636*C*F*I*a^2*d0 + 555*C*I^3*X*d0^3 + 15624*C*I*X^3*a^2*d0 - 13568*C*I*X^2*a^2*d1 + 1272*C*I*X*a^2*d2 + 144*E^2*a^4 - 2316*E*I^2*a^2*d0^2 + 59840*E*X^2*a^4 - 1408*F*X*a^4 - 144*G*a^4 + 111*I^4*d0^4 + 2248*I^2*X^2*a^2*d0^2 - 6784*I^2*X*a^2*d0*d1 + 636*I^2*a^2*d0*d2 + 1548*I^2*a^2*d1^2 - 63040*X^4*a^4

noncomputable def partRight1W0m {L : Type} [Field L] (a C B X E F I d1 : L) : L :=
  5344*B^3*a^4 + 23008*B^2*X*a^4 - 1548*B*C*I*a^2*d1 + 10296*B*E*a^4 - 57968*B*X^2*a^4 + 1548*C*I*X*a^2*d1 - 11696*E*X*a^4 - 144*F*a^4 + 26528*X^3*a^4

noncomputable def partRight2W0m {L : Type} [Field L] (a B X E : L) : L :=
  -2360*B^2*a^4 + 6464*B*X*a^4 + 480*E*a^4 - 3200*X^2*a^4

noncomputable def partRight3W0m {L : Type} [Field L] (a B X : L) : L :=
  -72*B*a^4 + 16*X*a^4

noncomputable def tailRightW0m {L : Type} [Field L] (a C B X E F G I d0 d1 d2 d3 : L) : L :=
  d0*partRight0W0m a C B X E F G I d0 d1 d2 + d1*partRight1W0m a C B X E F I d1 + d2*partRight2W0m a B X E + d3*partRight3W0m a B X

noncomputable def baseW0m {L : Type} [Field L] (a C B X E F G : L) : L :=
  -4528*B^5*C*a^4 - 5680*B^4*C*X*a^4 - 12648*B^3*C*E*a^4 + 30832*B^3*C*X^2*a^4 + 26768*B^2*C*E*X*a^4 + 1048*B^2*C*F*a^4 - 68416*B^2*C*X^3*a^4 - 2232*B*C*E^2*a^4 - 33136*B*C*E*X^2*a^4 - 768*B*C*F*X*a^4 + 72*B*C*G*a^4 + 59200*B*C*X^4*a^4 + 832*C*E^2*X*a^4 + 336*C*E*F*a^4 + 13568*C*E*X^3*a^4 + 480*C*F*X^2*a^4 - 128*C*G*X*a^4 - 16640*C*X^5*a^4

theorem expandRightW0m {L : Type} [Field L] (a C B X E F G I d0 d1 d2 d3 : L) (hc : C^2= -4*a^2) :
    gRightW0m a B X E F G (C*(X-B)+I*d0) (C*(E+B^2)+I*d1)
        (C*(F-2*B^3)+I*d2) (C*(G+6*B^4)+I*d3) =
    baseW0m a C B X E F G + I*tailRightW0m a C B X E F G I d0 d1 d2 d3 := by
  unfold gRightW0m tailRightW0m partRight0W0m partRight1W0m partRight2W0m partRight3W0m baseW0m
  linear_combination (-111*B^5*C^3 - 396*B^5*C*a^2 + 555*B^4*C^3*X + 555*B^4*C^2*I*d0 - 6104*B^4*C*X*a^2 - 2472*B^4*I*a^2*d0 - 1110*B^3*C^3*X^2 - 2220*B^3*C^2*I*X*d0 + 816*B^3*C*E*a^2 - 1110*B^3*C*I^2*d0^2 + 3340*B^3*C*X^2*a^2 + 15944*B^3*I*X*a^2*d0 - 1500*B^3*I*a^2*d1 + 1110*B^2*C^3*X^3 + 3330*B^2*C^2*I*X^2*d0 - 13828*B^2*C*E*X*a^2 + 636*B^2*C*F*a^2 + 3330*B^2*C*I^2*X*d0^2 + 17912*B^2*C*X^3*a^2 - 7044*B^2*E*I*a^2*d0 + 1110*B^2*I^3*d0^3 + 10936*B^2*I*X^2*a^2*d0 - 6880*B^2*I*X*a^2*d1 + 636*B^2*I*a^2*d2 - 555*B*C^3*X^4 - 2220*B*C^2*I*X^3*d0 - 1548*B*C*E^2*a^2 + 22112*B*C*E*X^2*a^2 - 1272*B*C*F*X*a^2 - 3330*B*C*I^2*X^2*d0^2 - 20996*B*C*X^4*a^2 + 30656*B*E*I*X*a^2*d0 - 3096*B*E*I*a^2*d1 - 1272*B*F*I*a^2*d0 - 2220*B*I^3*X*d0^3 - 40704*B*I*X^3*a^2*d0 + 15164*B*I*X^2*a^2*d1 - 1272*B*I*X*a^2*d2 + 111*C^3*X^5 + 555*C^2*I*X^4*d0 + 1548*C*E^2*X*a^2 - 9100*C*E*X^3*a^2 + 636*C*F*X^2*a^2 + 1110*C*I^2*X^3*d0^2 + 6244*C*X^5*a^2 + 1548*E^2*I*a^2*d0 - 20516*E*I*X^2*a^2*d0 + 3096*E*I*X*a^2*d1 + 1272*F*I*X*a^2*d0 + 1110*I^3*X^2*d0^3 + 17844*I*X^4*a^2*d0 - 6784*I*X^3*a^2*d1 + 636*I*X^2*a^2*d2)*hc

theorem mempartRight0W0m {O : ValuationSubring K} {a C B X E F G I d0 d1 d2 : K}
    (ma : a∈O) (mC : C∈O) (mB : B∈O) (mX : X∈O) (mE : E∈O) (mF : F∈O) (mG : G∈O) (mI : I∈O) (md0 : d0∈O) (md1 : d1∈O) (md2 : d2∈O) :
    partRight0W0m a C B X E F G I d0 d1 d2 ∈ O := by
  have n96 : (96:K)∈O := natCast_mem O.toSubring 96
  have n111 : (111:K)∈O := natCast_mem O.toSubring 111
  have n144 : (144:K)∈O := natCast_mem O.toSubring 144
  have n555 : (555:K)∈O := natCast_mem O.toSubring 555
  have n636 : (636:K)∈O := natCast_mem O.toSubring 636
  have n1272 : (1272:K)∈O := natCast_mem O.toSubring 1272
  have n1408 : (1408:K)∈O := natCast_mem O.toSubring 1408
  have n1536 : (1536:K)∈O := natCast_mem O.toSubring 1536
  have n1548 : (1548:K)∈O := natCast_mem O.toSubring 1548
  have n1596 : (1596:K)∈O := natCast_mem O.toSubring 1596
  have n2248 : (2248:K)∈O := natCast_mem O.toSubring 2248
  have n2316 : (2316:K)∈O := natCast_mem O.toSubring 2316
  have n3096 : (3096:K)∈O := natCast_mem O.toSubring 3096
  have n4824 : (4824:K)∈O := natCast_mem O.toSubring 4824
  have n5728 : (5728:K)∈O := natCast_mem O.toSubring 5728
  have n5916 : (5916:K)∈O := natCast_mem O.toSubring 5916
  have n6784 : (6784:K)∈O := natCast_mem O.toSubring 6784
  have n8544 : (8544:K)∈O := natCast_mem O.toSubring 8544
  have n11800 : (11800:K)∈O := natCast_mem O.toSubring 11800
  have n13568 : (13568:K)∈O := natCast_mem O.toSubring 13568
  have n13732 : (13732:K)∈O := natCast_mem O.toSubring 13732
  have n14544 : (14544:K)∈O := natCast_mem O.toSubring 14544
  have n15624 : (15624:K)∈O := natCast_mem O.toSubring 15624
  have n16200 : (16200:K)∈O := natCast_mem O.toSubring 16200
  have n16760 : (16760:K)∈O := natCast_mem O.toSubring 16760
  have n33856 : (33856:K)∈O := natCast_mem O.toSubring 33856
  have n36192 : (36192:K)∈O := natCast_mem O.toSubring 36192
  have n56352 : (56352:K)∈O := natCast_mem O.toSubring 56352
  have n59840 : (59840:K)∈O := natCast_mem O.toSubring 59840
  have n63040 : (63040:K)∈O := natCast_mem O.toSubring 63040
  have n92224 : (92224:K)∈O := natCast_mem O.toSubring 92224
  have n146368 : (146368:K)∈O := natCast_mem O.toSubring 146368
  exact (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n14544 (O.pow_mem mB 4)) (O.pow_mem ma 4)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n5916 (O.pow_mem mB 3)) mC) mI) (O.pow_mem ma 2)) md0)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n36192 (O.pow_mem mB 3)) mX) (O.pow_mem ma 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n11800 (O.pow_mem mB 2)) mC) mI) mX) (O.pow_mem ma 2)) md0)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n96 (O.pow_mem mB 2)) mC) mI) (O.pow_mem ma 2)) md1)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n33856 (O.pow_mem mB 2)) mE) (O.pow_mem ma 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n4824 (O.pow_mem mB 2)) (O.pow_mem mI 2)) (O.pow_mem ma 2)) (O.pow_mem md0 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n56352 (O.pow_mem mB 2)) (O.pow_mem mX 2)) (O.pow_mem ma 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n8544 mB) mC) mE) mI) (O.pow_mem ma 2)) md0)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n555 mB) mC) (O.pow_mem mI 3)) (O.pow_mem md0 3))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n16200 mB) mC) mI) (O.pow_mem mX 2)) (O.pow_mem ma 2)) md0)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n16760 mB) mC) mI) mX) (O.pow_mem ma 2)) md1)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1272 mB) mC) mI) (O.pow_mem ma 2)) md2)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n92224 mB) mE) mX) (O.pow_mem ma 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1536 mB) mF) (O.pow_mem ma 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n5728 mB) (O.pow_mem mI 2)) mX) (O.pow_mem ma 2)) (O.pow_mem md0 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1596 mB) (O.pow_mem mI 2)) (O.pow_mem ma 2)) md0) md1)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n146368 mB) (O.pow_mem mX 3)) (O.pow_mem ma 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n13732 mC) mE) mI) mX) (O.pow_mem ma 2)) md0)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n3096 mC) mE) mI) (O.pow_mem ma 2)) md1)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n636 mC) mF) mI) (O.pow_mem ma 2)) md0)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n555 mC) (O.pow_mem mI 3)) mX) (O.pow_mem md0 3))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n15624 mC) mI) (O.pow_mem mX 3)) (O.pow_mem ma 2)) md0)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n13568 mC) mI) (O.pow_mem mX 2)) (O.pow_mem ma 2)) md1)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1272 mC) mI) mX) (O.pow_mem ma 2)) md2)) (O.toSubring.mul_mem (O.toSubring.mul_mem n144 (O.pow_mem mE 2)) (O.pow_mem ma 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n2316 mE) (O.pow_mem mI 2)) (O.pow_mem ma 2)) (O.pow_mem md0 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n59840 mE) (O.pow_mem mX 2)) (O.pow_mem ma 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1408 mF) mX) (O.pow_mem ma 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem n144 mG) (O.pow_mem ma 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem n111 (O.pow_mem mI 4)) (O.pow_mem md0 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n2248 (O.pow_mem mI 2)) (O.pow_mem mX 2)) (O.pow_mem ma 2)) (O.pow_mem md0 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n6784 (O.pow_mem mI 2)) mX) (O.pow_mem ma 2)) md0) md1)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n636 (O.pow_mem mI 2)) (O.pow_mem ma 2)) md0) md2)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1548 (O.pow_mem mI 2)) (O.pow_mem ma 2)) (O.pow_mem md1 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem n63040 (O.pow_mem mX 4)) (O.pow_mem ma 4)))

theorem mempartRight1W0m {O : ValuationSubring K} {a C B X E F I d1 : K}
    (ma : a∈O) (mC : C∈O) (mB : B∈O) (mX : X∈O) (mE : E∈O) (mF : F∈O) (mI : I∈O) (md1 : d1∈O) :
    partRight1W0m a C B X E F I d1 ∈ O := by
  have n144 : (144:K)∈O := natCast_mem O.toSubring 144
  have n1548 : (1548:K)∈O := natCast_mem O.toSubring 1548
  have n5344 : (5344:K)∈O := natCast_mem O.toSubring 5344
  have n10296 : (10296:K)∈O := natCast_mem O.toSubring 10296
  have n11696 : (11696:K)∈O := natCast_mem O.toSubring 11696
  have n23008 : (23008:K)∈O := natCast_mem O.toSubring 23008
  have n26528 : (26528:K)∈O := natCast_mem O.toSubring 26528
  have n57968 : (57968:K)∈O := natCast_mem O.toSubring 57968
  exact (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n5344 (O.pow_mem mB 3)) (O.pow_mem ma 4)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n23008 (O.pow_mem mB 2)) mX) (O.pow_mem ma 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1548 mB) mC) mI) (O.pow_mem ma 2)) md1)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n10296 mB) mE) (O.pow_mem ma 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n57968 mB) (O.pow_mem mX 2)) (O.pow_mem ma 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1548 mC) mI) mX) (O.pow_mem ma 2)) md1)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n11696 mE) mX) (O.pow_mem ma 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem n144 mF) (O.pow_mem ma 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem n26528 (O.pow_mem mX 3)) (O.pow_mem ma 4)))

theorem mempartRight2W0m {O : ValuationSubring K} {a B X E : K}
    (ma : a∈O) (mB : B∈O) (mX : X∈O) (mE : E∈O) :
    partRight2W0m a B X E ∈ O := by
  have n480 : (480:K)∈O := natCast_mem O.toSubring 480
  have n2360 : (2360:K)∈O := natCast_mem O.toSubring 2360
  have n3200 : (3200:K)∈O := natCast_mem O.toSubring 3200
  have n6464 : (6464:K)∈O := natCast_mem O.toSubring 6464
  exact (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.neg_mem n2360) (O.pow_mem mB 2)) (O.pow_mem ma 4)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n6464 mB) mX) (O.pow_mem ma 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem n480 mE) (O.pow_mem ma 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem n3200 (O.pow_mem mX 2)) (O.pow_mem ma 4)))

theorem mempartRight3W0m {O : ValuationSubring K} {a B X : K}
    (ma : a∈O) (mB : B∈O) (mX : X∈O) :
    partRight3W0m a B X ∈ O := by
  have n16 : (16:K)∈O := natCast_mem O.toSubring 16
  have n72 : (72:K)∈O := natCast_mem O.toSubring 72
  exact (O.toSubring.add_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.neg_mem n72) mB) (O.pow_mem ma 4)) (O.toSubring.mul_mem (O.toSubring.mul_mem n16 mX) (O.pow_mem ma 4)))

theorem tinyRightW0m {O : ValuationSubring K} {a C B X E F G I d0 d1 d2 d3 : K}
    (ma : a∈O) (mC : C∈O) (mB : B∈O) (mX : X∈O) (mE : E∈O) (mF : F∈O) (mG : G∈O) (mI : I∈O) (md0 : Reduces O d0 0) (md1 : Reduces O d1 0) (md2 : Reduces O d2 0) (md3 : Reduces O d3 0) :
    Reduces O (tailRightW0m a C B X E F G I d0 d1 d2 d3) 0 := by
  have y0 := smulW1f md0 (mempartRight0W0m ma mC mB mX mE mF mG mI (as_member md0) (as_member md1) (as_member md2))
  have y1 := smulW1f md1 (mempartRight1W0m ma mC mB mX mE mF mI (as_member md1))
  have y2 := smulW1f md2 (mempartRight2W0m ma mB mX mE)
  have y3 := smulW1f md3 (mempartRight3W0m ma mB mX)
  exact (saddW1f (saddW1f (saddW1f y0 y1) y2) y3)

end QSR.Integration.Ord.AxisField.Lower
