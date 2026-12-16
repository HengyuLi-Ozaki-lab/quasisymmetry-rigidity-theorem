import FormsGW0m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3800000000
set_option maxRecDepth 300000
attribute [local instance] czW1f

noncomputable def partDeep0W0m {L : Type} [Field L] (a C B X E F G I d0 d1 d2 d3 : L) : L :=
  368*B^4*a^2*d0 + 324*B^3*C*I*d0^2 - 10864*B^3*X*a^2*d0 - 16*B^3*a^2*d1 - 996*B^2*C*I*X*d0^2 - 864*B^2*C*I*d0*d1 + 4152*B^2*E*a^2*d0 - 69*B^2*I^2*d0^3 + 4704*B^2*X^2*a^2*d0 + 17376*B^2*X*a^2*d1 - 3832*B^2*a^2*d2 + 696*B*C*E*I*d0^2 - 360*B*C*I*X^2*d0^2 + 3888*B*C*I*X*d0*d1 - 828*B*C*I*d0*d2 - 936*B*C*I*d1^2 - 13352*B*E*X*a^2*d0 + 6360*B*E*a^2*d1 + 2160*B*F*a^2*d0 + 6*B*I^2*X*d0^3 + 600*B*I^2*d0^2*d1 + 4944*B*X^3*a^2*d0 - 24848*B*X^2*a^2*d1 + 7792*B*X*a^2*d2 - 264*B*a^2*d3 - 792*C*E*I*X*d0^2 + 936*C*E*I*d0*d1 + 276*C*F*I*d0^2 + 384*C*I*X^3*d0^2 - 2088*C*I*X^2*d0*d1 + 828*C*I*X*d0*d2 + 936*C*I*X*d1^2 - 960*E^2*a^2*d0 - 24*E*I^2*d0^3 + 6912*E*X^2*a^2*d0 - 6112*E*X*a^2*d1 - 96*E*a^2*d2 - 1824*F*X*a^2*d0 - 528*F*a^2*d1 - 192*G*a^2*d0 + 96*I^2*X^2*d0^3 - 696*I^2*X*d0^2*d1 + 276*I^2*d0^2*d2 + 468*I^2*d0*d1^2 - 2304*X^4*a^2*d0 + 8832*X^3*a^2*d1 - 4288*X^2*a^2*d2 + 416*X*a^2*d3

noncomputable def partDeep1W0m {L : Type} [Field L] (a B X E d1 d2 d3 : L) : L :=
  -2476*B^2*a^2*d1 + 4600*B*X*a^2*d1 - 336*B*a^2*d2 - 240*E*a^2*d1 - 2560*X^2*a^2*d1 + 720*X*a^2*d2 + 48*a^2*d3

noncomputable def partDeep2W0m {L : Type} [Field L] (a d2 : L) : L :=
  48*a^2*d2

noncomputable def tailDeepW0m {L : Type} [Field L] (a C B X E F G I d0 d1 d2 d3 : L) : L :=
  d0*partDeep0W0m a C B X E F G I d0 d1 d2 d3 + d1*partDeep1W0m a B X E d1 d2 d3 + d2*partDeep2W0m a d2

noncomputable def linearW0m {L : Type} [Field L] (a C B X E F G d0 d1 d2 d3 : L) : L :=
  1200*B^5*C*a^2*d0 + 8416*B^4*C*X*a^2*d0 - 1288*B^4*C*a^2*d1 - 1576*B^3*C*E*a^2*d0 - 8720*B^3*C*X^2*a^2*d0 - 4640*B^3*C*X*a^2*d1 + 1096*B^3*C*a^2*d2 + 13440*B^2*C*E*X*a^2*d0 - 4304*B^2*C*E*a^2*d1 - 2056*B^2*C*F*a^2*d0 - 1920*B^2*C*X^3*a^2*d0 + 13488*B^2*C*X^2*a^2*d1 - 4280*B^2*C*X*a^2*d2 + 312*B^2*C*a^2*d3 + 792*B*C*E^2*a^2*d0 - 15264*B*C*E*X^2*a^2*d0 + 6696*B*C*E*X*a^2*d1 - 240*B*C*E*a^2*d2 + 2512*B*C*F*X*a^2*d0 + 192*B*C*F*a^2*d1 + 120*B*C*G*a^2*d0 + 5472*B*C*X^4*a^2*d0 - 12176*B*C*X^3*a^2*d1 + 5456*B*C*X^2*a^2*d2 - 680*B*C*X*a^2*d3 - 544*C*E^2*X*a^2*d0 - 480*C*E^2*a^2*d1 - 624*C*E*F*a^2*d0 + 5184*C*E*X^3*a^2*d0 - 3744*C*E*X^2*a^2*d1 + 624*C*E*X*a^2*d2 + 48*C*E*a^2*d3 - 1312*C*F*X^2*a^2*d0 + 192*C*F*X*a^2*d1 + 96*C*F*a^2*d2 + 32*C*G*X*a^2*d0 + 48*C*G*a^2*d1 - 1536*C*X^5*a^2*d0 + 3264*C*X^4*a^2*d1 - 2080*C*X^3*a^2*d2 + 416*C*X^2*a^2*d3

theorem expandDeepW0m {L : Type} [Field L] (a C B X E F G I d0 d1 d2 d3 : L) (hc : C^2= -4*a^2) :
    gDeepW0m a B X E F G (C*(X-B)+I*d0) (C*(E+B^2)+I*d1)
        (C*(F-2*B^3)+I*d2) (C*(G+6*B^4)+I*d3) =
    I*linearW0m a C B X E F G d0 d1 d2 d3 + I^2*tailDeepW0m a C B X E F G I d0 d1 d2 d3 := by
  unfold gDeepW0m tailDeepW0m partDeep0W0m partDeep1W0m partDeep2W0m linearW0m
  linear_combination (351*B^6*C^2 + 186*B^5*C^2*X - 516*B^5*C*I*d0 - 2944*B^5*X*a^2 + 312*B^4*C^2*E - 2106*B^4*C^2*X^2 - 2292*B^4*C*I*X*d0 + 336*B^4*C*I*d1 - 376*B^4*E*a^2 - 90*B^4*I^2*d0^2 + 2680*B^4*X^2*a^2 + 720*B^3*C^2*E*X - 276*B^3*C^2*F + 2064*B^3*C^2*X^3 + 24*B^3*C*E*I*d0 + 4836*B^3*C*I*X^2*d0 + 624*B^3*C*I*X*d1 - 276*B^3*C*I*d2 - 4224*B^3*E*X*a^2 + 472*B^3*F*a^2 + 3096*B^3*I^2*X*d0^2 - 72*B^3*I^2*d0*d1 + 848*B^3*X^3*a^2 + 468*B^2*C^2*E^2 - 3096*B^2*C^2*E*X^2 + 828*B^2*C^2*F*X - 213*B^2*C^2*X^4 - 4104*B^2*C*E*I*X*d0 + 936*B^2*C*E*I*d1 + 828*B^2*C*F*I*d0 - 1284*B^2*C*I*X^3*d0 - 2952*B^2*C*I*X^2*d1 + 828*B^2*C*I*X*d2 - 916*B^2*E^2*a^2 - 1008*B^2*E*I^2*d0^2 + 6840*B^2*E*X^2*a^2 - 1016*B^2*F*X*a^2 + 120*B^2*G*a^2 - 1998*B^2*I^2*X^2*d0^2 - 3816*B^2*I^2*X*d0*d1 + 828*B^2*I^2*d0*d2 + 468*B^2*I^2*d1^2 - 2916*B^2*X^4*a^2 - 936*B*C^2*E^2*X + 2784*B*C^2*E*X^3 - 828*B*C^2*F*X^2 - 378*B*C^2*X^5 - 936*B*C*E^2*I*d0 + 6264*B*C*E*I*X^2*d0 - 1872*B*C*E*I*X*d1 - 1656*B*C*F*I*X*d0 - 1128*B*C*I*X^4*d0 + 2688*B*C*I*X^3*d1 - 828*B*C*I*X^2*d2 + 272*B*E^2*X*a^2 + 288*B*E*F*a^2 + 4176*B*E*I^2*X*d0^2 - 1872*B*E*I^2*d0*d1 - 5176*B*E*X^3*a^2 - 828*B*F*I^2*d0^2 + 1328*B*F*X^2*a^2 - 296*B*G*X*a^2 - 1116*B*I^2*X^3*d0^2 + 5976*B*I^2*X^2*d0*d1 - 1656*B*I^2*X*d0*d2 - 936*B*I^2*X*d1^2 + 1992*B*X^5*a^2 + 468*C^2*E^2*X^2 - 720*C^2*E*X^4 + 276*C^2*F*X^3 + 96*C^2*X^6 + 936*C*E^2*I*X*d0 - 2184*C*E*I*X^3*d0 + 936*C*E*I*X^2*d1 + 828*C*F*I*X^2*d0 + 384*C*I*X^5*d0 - 696*C*I*X^4*d1 + 276*C*I*X^3*d2 - 240*E^3*a^2 + 468*E^2*I^2*d0^2 - 272*E^2*X^2*a^2 + 96*E*F*X*a^2 + 48*E*G*a^2 - 2232*E*I^2*X^2*d0^2 + 1872*E*I^2*X*d0*d1 + 1344*E*X^4*a^2 + 48*F^2*a^2 + 828*F*I^2*X*d0^2 - 592*F*X^3*a^2 + 224*G*X^2*a^2 + 576*I^2*X^4*d0^2 - 2088*I^2*X^3*d0*d1 + 828*I^2*X^2*d0*d2 + 468*I^2*X^2*d1^2 - 384*X^6*a^2)*hc

theorem mempartDeep0W0m {O : ValuationSubring K} {a C B X E F G I d0 d1 d2 d3 : K}
    (ma : a∈O) (mC : C∈O) (mB : B∈O) (mX : X∈O) (mE : E∈O) (mF : F∈O) (mG : G∈O) (mI : I∈O) (md0 : d0∈O) (md1 : d1∈O) (md2 : d2∈O) (md3 : d3∈O) :
    partDeep0W0m a C B X E F G I d0 d1 d2 d3 ∈ O := by
  have n6 : (6:K)∈O := natCast_mem O.toSubring 6
  have n16 : (16:K)∈O := natCast_mem O.toSubring 16
  have n24 : (24:K)∈O := natCast_mem O.toSubring 24
  have n69 : (69:K)∈O := natCast_mem O.toSubring 69
  have n96 : (96:K)∈O := natCast_mem O.toSubring 96
  have n192 : (192:K)∈O := natCast_mem O.toSubring 192
  have n264 : (264:K)∈O := natCast_mem O.toSubring 264
  have n276 : (276:K)∈O := natCast_mem O.toSubring 276
  have n324 : (324:K)∈O := natCast_mem O.toSubring 324
  have n360 : (360:K)∈O := natCast_mem O.toSubring 360
  have n368 : (368:K)∈O := natCast_mem O.toSubring 368
  have n384 : (384:K)∈O := natCast_mem O.toSubring 384
  have n416 : (416:K)∈O := natCast_mem O.toSubring 416
  have n468 : (468:K)∈O := natCast_mem O.toSubring 468
  have n528 : (528:K)∈O := natCast_mem O.toSubring 528
  have n600 : (600:K)∈O := natCast_mem O.toSubring 600
  have n696 : (696:K)∈O := natCast_mem O.toSubring 696
  have n792 : (792:K)∈O := natCast_mem O.toSubring 792
  have n828 : (828:K)∈O := natCast_mem O.toSubring 828
  have n864 : (864:K)∈O := natCast_mem O.toSubring 864
  have n936 : (936:K)∈O := natCast_mem O.toSubring 936
  have n960 : (960:K)∈O := natCast_mem O.toSubring 960
  have n996 : (996:K)∈O := natCast_mem O.toSubring 996
  have n1824 : (1824:K)∈O := natCast_mem O.toSubring 1824
  have n2088 : (2088:K)∈O := natCast_mem O.toSubring 2088
  have n2160 : (2160:K)∈O := natCast_mem O.toSubring 2160
  have n2304 : (2304:K)∈O := natCast_mem O.toSubring 2304
  have n3832 : (3832:K)∈O := natCast_mem O.toSubring 3832
  have n3888 : (3888:K)∈O := natCast_mem O.toSubring 3888
  have n4152 : (4152:K)∈O := natCast_mem O.toSubring 4152
  have n4288 : (4288:K)∈O := natCast_mem O.toSubring 4288
  have n4704 : (4704:K)∈O := natCast_mem O.toSubring 4704
  have n4944 : (4944:K)∈O := natCast_mem O.toSubring 4944
  have n6112 : (6112:K)∈O := natCast_mem O.toSubring 6112
  have n6360 : (6360:K)∈O := natCast_mem O.toSubring 6360
  have n6912 : (6912:K)∈O := natCast_mem O.toSubring 6912
  have n7792 : (7792:K)∈O := natCast_mem O.toSubring 7792
  have n8832 : (8832:K)∈O := natCast_mem O.toSubring 8832
  have n10864 : (10864:K)∈O := natCast_mem O.toSubring 10864
  have n13352 : (13352:K)∈O := natCast_mem O.toSubring 13352
  have n17376 : (17376:K)∈O := natCast_mem O.toSubring 17376
  have n24848 : (24848:K)∈O := natCast_mem O.toSubring 24848
  exact (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n368 (O.pow_mem mB 4)) (O.pow_mem ma 2)) md0) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n324 (O.pow_mem mB 3)) mC) mI) (O.pow_mem md0 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n10864 (O.pow_mem mB 3)) mX) (O.pow_mem ma 2)) md0)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n16 (O.pow_mem mB 3)) (O.pow_mem ma 2)) md1)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n996 (O.pow_mem mB 2)) mC) mI) mX) (O.pow_mem md0 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n864 (O.pow_mem mB 2)) mC) mI) md0) md1)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n4152 (O.pow_mem mB 2)) mE) (O.pow_mem ma 2)) md0)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n69 (O.pow_mem mB 2)) (O.pow_mem mI 2)) (O.pow_mem md0 3))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n4704 (O.pow_mem mB 2)) (O.pow_mem mX 2)) (O.pow_mem ma 2)) md0)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n17376 (O.pow_mem mB 2)) mX) (O.pow_mem ma 2)) md1)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n3832 (O.pow_mem mB 2)) (O.pow_mem ma 2)) md2)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n696 mB) mC) mE) mI) (O.pow_mem md0 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n360 mB) mC) mI) (O.pow_mem mX 2)) (O.pow_mem md0 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n3888 mB) mC) mI) mX) md0) md1)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n828 mB) mC) mI) md0) md2)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n936 mB) mC) mI) (O.pow_mem md1 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n13352 mB) mE) mX) (O.pow_mem ma 2)) md0)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n6360 mB) mE) (O.pow_mem ma 2)) md1)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n2160 mB) mF) (O.pow_mem ma 2)) md0)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n6 mB) (O.pow_mem mI 2)) mX) (O.pow_mem md0 3))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n600 mB) (O.pow_mem mI 2)) (O.pow_mem md0 2)) md1)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n4944 mB) (O.pow_mem mX 3)) (O.pow_mem ma 2)) md0)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n24848 mB) (O.pow_mem mX 2)) (O.pow_mem ma 2)) md1)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n7792 mB) mX) (O.pow_mem ma 2)) md2)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n264 mB) (O.pow_mem ma 2)) md3)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n792 mC) mE) mI) mX) (O.pow_mem md0 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n936 mC) mE) mI) md0) md1)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n276 mC) mF) mI) (O.pow_mem md0 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n384 mC) mI) (O.pow_mem mX 3)) (O.pow_mem md0 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n2088 mC) mI) (O.pow_mem mX 2)) md0) md1)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n828 mC) mI) mX) md0) md2)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n936 mC) mI) mX) (O.pow_mem md1 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n960 (O.pow_mem mE 2)) (O.pow_mem ma 2)) md0)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n24 mE) (O.pow_mem mI 2)) (O.pow_mem md0 3))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n6912 mE) (O.pow_mem mX 2)) (O.pow_mem ma 2)) md0)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n6112 mE) mX) (O.pow_mem ma 2)) md1)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n96 mE) (O.pow_mem ma 2)) md2)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1824 mF) mX) (O.pow_mem ma 2)) md0)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n528 mF) (O.pow_mem ma 2)) md1)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n192 mG) (O.pow_mem ma 2)) md0)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n96 (O.pow_mem mI 2)) (O.pow_mem mX 2)) (O.pow_mem md0 3))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n696 (O.pow_mem mI 2)) mX) (O.pow_mem md0 2)) md1)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n276 (O.pow_mem mI 2)) (O.pow_mem md0 2)) md2)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n468 (O.pow_mem mI 2)) md0) (O.pow_mem md1 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n2304 (O.pow_mem mX 4)) (O.pow_mem ma 2)) md0)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n8832 (O.pow_mem mX 3)) (O.pow_mem ma 2)) md1)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n4288 (O.pow_mem mX 2)) (O.pow_mem ma 2)) md2)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n416 mX) (O.pow_mem ma 2)) md3))

theorem mempartDeep1W0m {O : ValuationSubring K} {a B X E d1 d2 d3 : K}
    (ma : a∈O) (mB : B∈O) (mX : X∈O) (mE : E∈O) (md1 : d1∈O) (md2 : d2∈O) (md3 : d3∈O) :
    partDeep1W0m a B X E d1 d2 d3 ∈ O := by
  have n48 : (48:K)∈O := natCast_mem O.toSubring 48
  have n240 : (240:K)∈O := natCast_mem O.toSubring 240
  have n336 : (336:K)∈O := natCast_mem O.toSubring 336
  have n720 : (720:K)∈O := natCast_mem O.toSubring 720
  have n2476 : (2476:K)∈O := natCast_mem O.toSubring 2476
  have n2560 : (2560:K)∈O := natCast_mem O.toSubring 2560
  have n4600 : (4600:K)∈O := natCast_mem O.toSubring 4600
  exact (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.neg_mem n2476) (O.pow_mem mB 2)) (O.pow_mem ma 2)) md1) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n4600 mB) mX) (O.pow_mem ma 2)) md1)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n336 mB) (O.pow_mem ma 2)) md2)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n240 mE) (O.pow_mem ma 2)) md1)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n2560 (O.pow_mem mX 2)) (O.pow_mem ma 2)) md1)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n720 mX) (O.pow_mem ma 2)) md2)) (O.toSubring.mul_mem (O.toSubring.mul_mem n48 (O.pow_mem ma 2)) md3))

theorem mempartDeep2W0m {O : ValuationSubring K} {a d2 : K}
    (ma : a∈O) (md2 : d2∈O) :
    partDeep2W0m a d2 ∈ O := by
  have n48 : (48:K)∈O := natCast_mem O.toSubring 48
  exact (O.toSubring.mul_mem (O.toSubring.mul_mem n48 (O.pow_mem ma 2)) md2)

theorem tinyDeepW0m {O : ValuationSubring K} {a C B X E F G I d0 d1 d2 d3 : K}
    (ma : a∈O) (mC : C∈O) (mB : B∈O) (mX : X∈O) (mE : E∈O) (mF : F∈O) (mG : G∈O) (mI : I∈O) (md0 : Reduces O d0 0) (md1 : Reduces O d1 0) (md2 : Reduces O d2 0) (md3 : Reduces O d3 0) :
    Reduces O (tailDeepW0m a C B X E F G I d0 d1 d2 d3) 0 := by
  have y0 := smulW1f md0 (mempartDeep0W0m ma mC mB mX mE mF mG mI (as_member md0) (as_member md1) (as_member md2) (as_member md3))
  have y1 := smulW1f md1 (mempartDeep1W0m ma mB mX mE (as_member md1) (as_member md2) (as_member md3))
  have y2 := smulW1f md2 (mempartDeep2W0m ma (as_member md2))
  exact (saddW1f (saddW1f y0 y1) y2)

end QSR.Integration.Ord.AxisField.Lower
