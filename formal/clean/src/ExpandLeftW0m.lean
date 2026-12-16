import FormsGW0m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3800000000
set_option maxRecDepth 300000
attribute [local instance] czW1f

noncomputable def partLeft0W0m {L : Type} [Field L] (a l C B X E F G I d0 d1 d2 : L) : L :=
  -360*B^4*a^3*l - 144*B^3*C*I*a*d0*l + 3312*B^3*X*a^3*l + 402*B^2*C*I*X*a*d0*l + 420*B^2*C*I*a*d1*l - 1896*B^2*E*a^3*l + 18*B^2*I^2*a*d0^2*l + 240*B^2*X^2*a^3*l - 618*B*C*E*I*a*d0*l + 900*B*C*I*X^2*a*d0*l - 2292*B*C*I*X*a*d1*l + 384*B*C*I*a*d2*l + 5808*B*E*X*a^3*l - 648*B*F*a^3*l + 108*B*I^2*X*a*d0^2*l - 474*B*I^2*a*d0*d1*l - 3936*B*X^3*a^3*l + 816*C*E*I*X*a*d0*l - 528*C*E*I*a*d1*l - 192*C*F*I*a*d0*l - 576*C*I*X^3*a*d0*l + 1344*C*I*X^2*a*d1*l - 384*C*I*X*a*d2*l + 288*E^2*a^3*l + 48*E*I^2*a*d0^2*l - 3264*E*X^2*a^3*l + 576*F*X*a^3*l + 48*G*a^3*l - 192*I^2*X^2*a*d0^2*l + 672*I^2*X*a*d0*d1*l - 192*I^2*a*d0*d2*l - 264*I^2*a*d1^2*l + 1536*X^4*a^3*l

noncomputable def partLeft1W0m {L : Type} [Field L] (a l C B X E F I d1 : L) : L :=
  -216*B^3*a^3*l - 4008*B^2*X*a^3*l + 264*B*C*I*a*d1*l - 1824*B*E*a^3*l + 6624*B*X^2*a^3*l - 264*C*I*X*a*d1*l + 1824*E*X*a^3*l + 48*F*a^3*l - 2496*X^3*a^3*l

noncomputable def partLeft2W0m {L : Type} [Field L] (a l B X E : L) : L :=
  840*B^2*a^3*l - 1848*B*X*a^3*l - 48*E*a^3*l + 960*X^2*a^3*l

noncomputable def partLeft3W0m {L : Type} [Field L] (a l B X : L) : L :=
  48*B*a^3*l - 48*X*a^3*l

noncomputable def tailLeftW0m {L : Type} [Field L] (a l C B X E F G I d0 d1 d2 d3 : L) : L :=
  d0*partLeft0W0m a l C B X E F G I d0 d1 d2 + d1*partLeft1W0m a l C B X E F I d1 + d2*partLeft2W0m a l B X E + d3*partLeft3W0m a l B X

theorem expandLeftW0m {L : Type} [Field L] (a l C B X E F G I d0 d1 d2 d3 : L) (hc : C^2= -4*a^2) :
    gLeftW0m a l B X E F G (C*(X-B)+I*d0) (C*(E+B^2)+I*d1)
        (C*(F-2*B^3)+I*d2) (C*(G+6*B^4)+I*d3) =
    I*tailLeftW0m a l C B X E F G I d0 d1 d2 d3 := by
  unfold gLeftW0m tailLeftW0m partLeft0W0m partLeft1W0m partLeft2W0m partLeft3W0m 
  linear_combination (156*B^5*C*a*l + 534*B^4*C*X*a*l - 30*B^4*I*a*d0*l + 6*B^3*C*E*a*l - 972*B^3*C*X^2*a*l - 1308*B^3*I*X*a*d0*l + 54*B^3*I*a*d1*l + 1236*B^2*C*E*X*a*l - 192*B^2*C*F*a*l - 210*B^2*C*X^3*a*l + 564*B^2*E*I*a*d0*l + 174*B^2*I*X^2*a*d0*l + 1092*B^2*I*X*a*d1*l - 192*B^2*I*a*d2*l + 264*B*C*E^2*a*l - 1962*B*C*E*X^2*a*l + 384*B*C*F*X*a*l + 684*B*C*X^4*a*l - 2580*B*E*I*X*a*d0*l + 528*B*E*I*a*d1*l + 384*B*F*I*a*d0*l + 1476*B*I*X^3*a*d0*l - 1818*B*I*X^2*a*d1*l + 384*B*I*X*a*d2*l - 264*C*E^2*X*a*l + 720*C*E*X^3*a*l - 192*C*F*X^2*a*l - 192*C*X^5*a*l - 264*E^2*I*a*d0*l + 1488*E*I*X^2*a*d0*l - 528*E*I*X*a*d1*l - 384*F*I*X*a*d0*l - 576*I*X^4*a*d0*l + 672*I*X^3*a*d1*l - 192*I*X^2*a*d2*l)*hc

theorem mempartLeft0W0m {O : ValuationSubring K} {a l C B X E F G I d0 d1 d2 : K}
    (ma : a∈O) (ml : l∈O) (mC : C∈O) (mB : B∈O) (mX : X∈O) (mE : E∈O) (mF : F∈O) (mG : G∈O) (mI : I∈O) (md0 : d0∈O) (md1 : d1∈O) (md2 : d2∈O) :
    partLeft0W0m a l C B X E F G I d0 d1 d2 ∈ O := by
  have n18 : (18:K)∈O := natCast_mem O.toSubring 18
  have n48 : (48:K)∈O := natCast_mem O.toSubring 48
  have n108 : (108:K)∈O := natCast_mem O.toSubring 108
  have n144 : (144:K)∈O := natCast_mem O.toSubring 144
  have n192 : (192:K)∈O := natCast_mem O.toSubring 192
  have n240 : (240:K)∈O := natCast_mem O.toSubring 240
  have n264 : (264:K)∈O := natCast_mem O.toSubring 264
  have n288 : (288:K)∈O := natCast_mem O.toSubring 288
  have n360 : (360:K)∈O := natCast_mem O.toSubring 360
  have n384 : (384:K)∈O := natCast_mem O.toSubring 384
  have n402 : (402:K)∈O := natCast_mem O.toSubring 402
  have n420 : (420:K)∈O := natCast_mem O.toSubring 420
  have n474 : (474:K)∈O := natCast_mem O.toSubring 474
  have n528 : (528:K)∈O := natCast_mem O.toSubring 528
  have n576 : (576:K)∈O := natCast_mem O.toSubring 576
  have n618 : (618:K)∈O := natCast_mem O.toSubring 618
  have n648 : (648:K)∈O := natCast_mem O.toSubring 648
  have n672 : (672:K)∈O := natCast_mem O.toSubring 672
  have n816 : (816:K)∈O := natCast_mem O.toSubring 816
  have n900 : (900:K)∈O := natCast_mem O.toSubring 900
  have n1344 : (1344:K)∈O := natCast_mem O.toSubring 1344
  have n1536 : (1536:K)∈O := natCast_mem O.toSubring 1536
  have n1896 : (1896:K)∈O := natCast_mem O.toSubring 1896
  have n2292 : (2292:K)∈O := natCast_mem O.toSubring 2292
  have n3264 : (3264:K)∈O := natCast_mem O.toSubring 3264
  have n3312 : (3312:K)∈O := natCast_mem O.toSubring 3312
  have n3936 : (3936:K)∈O := natCast_mem O.toSubring 3936
  have n5808 : (5808:K)∈O := natCast_mem O.toSubring 5808
  exact (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.neg_mem n360) (O.pow_mem mB 4)) (O.pow_mem ma 3)) ml) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n144 (O.pow_mem mB 3)) mC) mI) ma) md0) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n3312 (O.pow_mem mB 3)) mX) (O.pow_mem ma 3)) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n402 (O.pow_mem mB 2)) mC) mI) mX) ma) md0) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n420 (O.pow_mem mB 2)) mC) mI) ma) md1) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1896 (O.pow_mem mB 2)) mE) (O.pow_mem ma 3)) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n18 (O.pow_mem mB 2)) (O.pow_mem mI 2)) ma) (O.pow_mem md0 2)) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n240 (O.pow_mem mB 2)) (O.pow_mem mX 2)) (O.pow_mem ma 3)) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n618 mB) mC) mE) mI) ma) md0) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n900 mB) mC) mI) (O.pow_mem mX 2)) ma) md0) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n2292 mB) mC) mI) mX) ma) md1) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n384 mB) mC) mI) ma) md2) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n5808 mB) mE) mX) (O.pow_mem ma 3)) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n648 mB) mF) (O.pow_mem ma 3)) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n108 mB) (O.pow_mem mI 2)) mX) ma) (O.pow_mem md0 2)) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n474 mB) (O.pow_mem mI 2)) ma) md0) md1) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n3936 mB) (O.pow_mem mX 3)) (O.pow_mem ma 3)) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n816 mC) mE) mI) mX) ma) md0) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n528 mC) mE) mI) ma) md1) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n192 mC) mF) mI) ma) md0) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n576 mC) mI) (O.pow_mem mX 3)) ma) md0) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1344 mC) mI) (O.pow_mem mX 2)) ma) md1) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n384 mC) mI) mX) ma) md2) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n288 (O.pow_mem mE 2)) (O.pow_mem ma 3)) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n48 mE) (O.pow_mem mI 2)) ma) (O.pow_mem md0 2)) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n3264 mE) (O.pow_mem mX 2)) (O.pow_mem ma 3)) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n576 mF) mX) (O.pow_mem ma 3)) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n48 mG) (O.pow_mem ma 3)) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n192 (O.pow_mem mI 2)) (O.pow_mem mX 2)) ma) (O.pow_mem md0 2)) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n672 (O.pow_mem mI 2)) mX) ma) md0) md1) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n192 (O.pow_mem mI 2)) ma) md0) md2) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n264 (O.pow_mem mI 2)) ma) (O.pow_mem md1 2)) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1536 (O.pow_mem mX 4)) (O.pow_mem ma 3)) ml))

theorem mempartLeft1W0m {O : ValuationSubring K} {a l C B X E F I d1 : K}
    (ma : a∈O) (ml : l∈O) (mC : C∈O) (mB : B∈O) (mX : X∈O) (mE : E∈O) (mF : F∈O) (mI : I∈O) (md1 : d1∈O) :
    partLeft1W0m a l C B X E F I d1 ∈ O := by
  have n48 : (48:K)∈O := natCast_mem O.toSubring 48
  have n216 : (216:K)∈O := natCast_mem O.toSubring 216
  have n264 : (264:K)∈O := natCast_mem O.toSubring 264
  have n1824 : (1824:K)∈O := natCast_mem O.toSubring 1824
  have n2496 : (2496:K)∈O := natCast_mem O.toSubring 2496
  have n4008 : (4008:K)∈O := natCast_mem O.toSubring 4008
  have n6624 : (6624:K)∈O := natCast_mem O.toSubring 6624
  exact (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.neg_mem n216) (O.pow_mem mB 3)) (O.pow_mem ma 3)) ml) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n4008 (O.pow_mem mB 2)) mX) (O.pow_mem ma 3)) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n264 mB) mC) mI) ma) md1) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1824 mB) mE) (O.pow_mem ma 3)) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n6624 mB) (O.pow_mem mX 2)) (O.pow_mem ma 3)) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n264 mC) mI) mX) ma) md1) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1824 mE) mX) (O.pow_mem ma 3)) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n48 mF) (O.pow_mem ma 3)) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n2496 (O.pow_mem mX 3)) (O.pow_mem ma 3)) ml))

theorem mempartLeft2W0m {O : ValuationSubring K} {a l B X E : K}
    (ma : a∈O) (ml : l∈O) (mB : B∈O) (mX : X∈O) (mE : E∈O) :
    partLeft2W0m a l B X E ∈ O := by
  have n48 : (48:K)∈O := natCast_mem O.toSubring 48
  have n840 : (840:K)∈O := natCast_mem O.toSubring 840
  have n960 : (960:K)∈O := natCast_mem O.toSubring 960
  have n1848 : (1848:K)∈O := natCast_mem O.toSubring 1848
  exact (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n840 (O.pow_mem mB 2)) (O.pow_mem ma 3)) ml) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1848 mB) mX) (O.pow_mem ma 3)) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n48 mE) (O.pow_mem ma 3)) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n960 (O.pow_mem mX 2)) (O.pow_mem ma 3)) ml))

theorem mempartLeft3W0m {O : ValuationSubring K} {a l B X : K}
    (ma : a∈O) (ml : l∈O) (mB : B∈O) (mX : X∈O) :
    partLeft3W0m a l B X ∈ O := by
  have n48 : (48:K)∈O := natCast_mem O.toSubring 48
  exact (O.toSubring.sub_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n48 mB) (O.pow_mem ma 3)) ml) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n48 mX) (O.pow_mem ma 3)) ml))

theorem tinyLeftW0m {O : ValuationSubring K} {a l C B X E F G I d0 d1 d2 d3 : K}
    (ma : a∈O) (ml : l∈O) (mC : C∈O) (mB : B∈O) (mX : X∈O) (mE : E∈O) (mF : F∈O) (mG : G∈O) (mI : I∈O) (md0 : Reduces O d0 0) (md1 : Reduces O d1 0) (md2 : Reduces O d2 0) (md3 : Reduces O d3 0) :
    Reduces O (tailLeftW0m a l C B X E F G I d0 d1 d2 d3) 0 := by
  have y0 := smulW1f md0 (mempartLeft0W0m ma ml mC mB mX mE mF mG mI (as_member md0) (as_member md1) (as_member md2))
  have y1 := smulW1f md1 (mempartLeft1W0m ma ml mC mB mX mE mF mI (as_member md1))
  have y2 := smulW1f md2 (mempartLeft2W0m ma ml mB mX mE)
  have y3 := smulW1f md3 (mempartLeft3W0m ma ml mB mX)
  exact (saddW1f (saddW1f (saddW1f y0 y1) y2) y3)

end QSR.Integration.Ord.AxisField.Lower
