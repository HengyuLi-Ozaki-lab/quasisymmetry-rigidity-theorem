import ScaledW0m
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

noncomputable def loTail50W0m {L : Type} [Field L] (a c l p5 p6 p7 p8 p10 p11 p13 p14 t e I B X E Z M J : L) : L :=
  -42*B^2*Z*a^3*l^3*t^2 + 48*B^2*Z*a^3*l*p6 - 60*B^2*Z*a^3*l + 36*B^2*Z*a^3*p5 + 408*B^2*a^2*c^2*e*p8 - 27*B*I^2*a^2*c^2*l*p7 + 6*B*M*a^3*l^3*t^2 - 360*B*M*a^3*l + 108*B*M*a^3*p5 - 348*B*X^2*a^3*c*p7 + 36*B*X*Z*a^3*l^3*t^2 - 216*B*X*Z*a^3*l - 24*B*X*Z*a^3*p5 + 704*B*X*a^2*c^2*e*p8 + 1233*B*Z^2*a^3*p7*t^4 + 27*B*Z*a^3*e*l^2*p7*t^2 - 432*B*Z*a^3*e*p10 + 144*B*Z*a^3*e*p13 - 252*B*Z*a^3*e*p6*p7 - 120*E*Z*a^3*l - 816*E*Z*a^2*c*p8*t^2 + 528*E*a^2*c^2*e*p8 + 9*I^2*a^2*c^3*e*l^2 + 144*I^2*a^2*c^2*e*p11 - 72*I^2*a^2*c^2*e*p14 + 228*I^2*a^2*c^2*e*p6*p8 + 54*I^2*a^2*c^2*e*p7^2 - 192*I^2*a^2*c^2*e*p8 - 84*J*a^3*l + 24*J*a^3*p5 + 168*M*X*a^3*l - 48*M*X*a^3*p5 + 18*M*Z*a^3*p7*t^4 - 808*X^2*a^2*c^2*e*p8 - 618*X*Z^2*a^3*p7*t^4 + 72*X*Z*a^3*e*p7 - 810*Z^3*a^3*l*t^6 + 6*Z^2*a^3*e*l^3*t^4 + 228*Z^2*a^3*e*l*p6*t^2 - 96*Z^2*a^3*e*l*t^2 - 48*Z^2*a^3*e*p5*t^2 + 196*Z^2*a^2*c^2*e*t^2 - 18*Z*a^2*c^2*e^2*l^2 - 1076*Z*a^2*c^2*e^2*p8*t^2 + 440*a^2*c^3*e^3*p8 + 18*a^2*c^2*e^3*l^2*p8 + 36*a^2*c^2*e^3*p8^2*t^2

noncomputable def loTail51W0m {L : Type} [Field L] (a c l p6 p7 p8 p11 p14 I B X E : L) : L :=
  9*B^2*I*a^2*c^2*l^2 - 720*B^2*I*a^2*c*p11 + 216*B^2*I*a^2*c*p14 - 384*B^2*I*a^2*c*p6*p8 - 108*B^2*I*a^2*c*p7^2 - 336*B^2*I*a^2*c*p8 + 288*B*I*X*a^2*c*p8 + 72*E*I*a^2*c*p8

noncomputable def loTail52W0m {L : Type} [Field L] (a c l p7 t B X E Z M J : L) : L :=
  -672*B^3*Z*a^3*p7*t + 108*B^2*M*a^3*p7*t - 216*B^2*X*Z*a^3*p7*t + 926*B^2*Z^2*a^3*l*t^3 - 756*B*E*Z*a^3*p7*t + 72*B*J*a^3*p7*t - 276*B*M*X*a^3*p7*t - 588*B*M*Z*a^3*l*t^3 + 540*B*X^2*Z*a^3*p7*t + 4256*B*X*Z^2*a^3*l*t^3 + 288*E*X*Z*a^3*p7*t + 1572*E*Z^2*a^3*l*t^3 + 1524*E*Z^2*a^2*c*t + 204*J*Z*a^3*l*t^3 - 12*M^2*a^3*l*t^3 + 640*M*X*Z*a^3*l*t^3 - 3736*X^2*Z^2*a^3*l*t^3

theorem nLo5W0m {L : Type} [Field L] (a c l w p5 p6 p7 p8 p10 p11 p13 p14 k t x d v p q e : L) :
    let I := e*k
    let B := e*w
    let X := e*x
    let E := e^2*d
    let Z := e*v
    let M := e^2*p
    let J := e^3*q
    e^4*gLo5W0m a c l w p5 p6 p7 p8 p10 p11 p13 p14 k t x d v p q=
    e*loTail50W0m a c l p5 p6 p7 p8 p10 p11 p13 p14 t e I B X E Z M J +
    I*loTail51W0m a c l p6 p7 p8 p11 p14 I B X E +
    t*loTail52W0m a c l p7 t B X E Z M J := by
  intro I B X E Z M J
  unfold gLo5W0m loTail50W0m loTail51W0m loTail52W0m I B X E Z M J
  ring

theorem memloTail50W0m {O : ValuationSubring K} {a c l p5 p6 p7 p8 p10 p11 p13 p14 t e I B X E Z M J : K}
    (ma : a∈O) (mc : c∈O) (ml : l∈O) (mp5 : p5∈O) (mp6 : p6∈O) (mp7 : p7∈O) (mp8 : p8∈O) (mp10 : p10∈O) (mp11 : p11∈O) (mp13 : p13∈O) (mp14 : p14∈O) (mt : t∈O) (me : e∈O) (mI : I∈O) (mB : B∈O) (mX : X∈O) (mE : E∈O) (mZ : Z∈O) (mM : M∈O) (mJ : J∈O) :
    loTail50W0m a c l p5 p6 p7 p8 p10 p11 p13 p14 t e I B X E Z M J ∈ O := by
  have n6 : (6:K)∈O := natCast_mem O.toSubring 6
  have n9 : (9:K)∈O := natCast_mem O.toSubring 9
  have n18 : (18:K)∈O := natCast_mem O.toSubring 18
  have n24 : (24:K)∈O := natCast_mem O.toSubring 24
  have n27 : (27:K)∈O := natCast_mem O.toSubring 27
  have n36 : (36:K)∈O := natCast_mem O.toSubring 36
  have n42 : (42:K)∈O := natCast_mem O.toSubring 42
  have n48 : (48:K)∈O := natCast_mem O.toSubring 48
  have n54 : (54:K)∈O := natCast_mem O.toSubring 54
  have n60 : (60:K)∈O := natCast_mem O.toSubring 60
  have n72 : (72:K)∈O := natCast_mem O.toSubring 72
  have n84 : (84:K)∈O := natCast_mem O.toSubring 84
  have n96 : (96:K)∈O := natCast_mem O.toSubring 96
  have n108 : (108:K)∈O := natCast_mem O.toSubring 108
  have n120 : (120:K)∈O := natCast_mem O.toSubring 120
  have n144 : (144:K)∈O := natCast_mem O.toSubring 144
  have n168 : (168:K)∈O := natCast_mem O.toSubring 168
  have n192 : (192:K)∈O := natCast_mem O.toSubring 192
  have n196 : (196:K)∈O := natCast_mem O.toSubring 196
  have n216 : (216:K)∈O := natCast_mem O.toSubring 216
  have n228 : (228:K)∈O := natCast_mem O.toSubring 228
  have n252 : (252:K)∈O := natCast_mem O.toSubring 252
  have n348 : (348:K)∈O := natCast_mem O.toSubring 348
  have n360 : (360:K)∈O := natCast_mem O.toSubring 360
  have n408 : (408:K)∈O := natCast_mem O.toSubring 408
  have n432 : (432:K)∈O := natCast_mem O.toSubring 432
  have n440 : (440:K)∈O := natCast_mem O.toSubring 440
  have n528 : (528:K)∈O := natCast_mem O.toSubring 528
  have n618 : (618:K)∈O := natCast_mem O.toSubring 618
  have n704 : (704:K)∈O := natCast_mem O.toSubring 704
  have n808 : (808:K)∈O := natCast_mem O.toSubring 808
  have n810 : (810:K)∈O := natCast_mem O.toSubring 810
  have n816 : (816:K)∈O := natCast_mem O.toSubring 816
  have n1076 : (1076:K)∈O := natCast_mem O.toSubring 1076
  have n1233 : (1233:K)∈O := natCast_mem O.toSubring 1233
  exact (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.neg_mem n42) (O.pow_mem mB 2)) mZ) (O.pow_mem ma 3)) (O.pow_mem ml 3)) (O.pow_mem mt 2)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n48 (O.pow_mem mB 2)) mZ) (O.pow_mem ma 3)) ml) mp6)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n60 (O.pow_mem mB 2)) mZ) (O.pow_mem ma 3)) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n36 (O.pow_mem mB 2)) mZ) (O.pow_mem ma 3)) mp5)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n408 (O.pow_mem mB 2)) (O.pow_mem ma 2)) (O.pow_mem mc 2)) me) mp8)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n27 mB) (O.pow_mem mI 2)) (O.pow_mem ma 2)) (O.pow_mem mc 2)) ml) mp7)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n6 mB) mM) (O.pow_mem ma 3)) (O.pow_mem ml 3)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n360 mB) mM) (O.pow_mem ma 3)) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n108 mB) mM) (O.pow_mem ma 3)) mp5)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n348 mB) (O.pow_mem mX 2)) (O.pow_mem ma 3)) mc) mp7)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n36 mB) mX) mZ) (O.pow_mem ma 3)) (O.pow_mem ml 3)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n216 mB) mX) mZ) (O.pow_mem ma 3)) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n24 mB) mX) mZ) (O.pow_mem ma 3)) mp5)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n704 mB) mX) (O.pow_mem ma 2)) (O.pow_mem mc 2)) me) mp8)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1233 mB) (O.pow_mem mZ 2)) (O.pow_mem ma 3)) mp7) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n27 mB) mZ) (O.pow_mem ma 3)) me) (O.pow_mem ml 2)) mp7) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n432 mB) mZ) (O.pow_mem ma 3)) me) mp10)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n144 mB) mZ) (O.pow_mem ma 3)) me) mp13)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n252 mB) mZ) (O.pow_mem ma 3)) me) mp6) mp7)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n120 mE) mZ) (O.pow_mem ma 3)) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n816 mE) mZ) (O.pow_mem ma 2)) mc) mp8) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n528 mE) (O.pow_mem ma 2)) (O.pow_mem mc 2)) me) mp8)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n9 (O.pow_mem mI 2)) (O.pow_mem ma 2)) (O.pow_mem mc 3)) me) (O.pow_mem ml 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n144 (O.pow_mem mI 2)) (O.pow_mem ma 2)) (O.pow_mem mc 2)) me) mp11)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n72 (O.pow_mem mI 2)) (O.pow_mem ma 2)) (O.pow_mem mc 2)) me) mp14)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n228 (O.pow_mem mI 2)) (O.pow_mem ma 2)) (O.pow_mem mc 2)) me) mp6) mp8)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n54 (O.pow_mem mI 2)) (O.pow_mem ma 2)) (O.pow_mem mc 2)) me) (O.pow_mem mp7 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n192 (O.pow_mem mI 2)) (O.pow_mem ma 2)) (O.pow_mem mc 2)) me) mp8)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n84 mJ) (O.pow_mem ma 3)) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n24 mJ) (O.pow_mem ma 3)) mp5)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n168 mM) mX) (O.pow_mem ma 3)) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n48 mM) mX) (O.pow_mem ma 3)) mp5)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n18 mM) mZ) (O.pow_mem ma 3)) mp7) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n808 (O.pow_mem mX 2)) (O.pow_mem ma 2)) (O.pow_mem mc 2)) me) mp8)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n618 mX) (O.pow_mem mZ 2)) (O.pow_mem ma 3)) mp7) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n72 mX) mZ) (O.pow_mem ma 3)) me) mp7)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n810 (O.pow_mem mZ 3)) (O.pow_mem ma 3)) ml) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n6 (O.pow_mem mZ 2)) (O.pow_mem ma 3)) me) (O.pow_mem ml 3)) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n228 (O.pow_mem mZ 2)) (O.pow_mem ma 3)) me) ml) mp6) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n96 (O.pow_mem mZ 2)) (O.pow_mem ma 3)) me) ml) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n48 (O.pow_mem mZ 2)) (O.pow_mem ma 3)) me) mp5) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n196 (O.pow_mem mZ 2)) (O.pow_mem ma 2)) (O.pow_mem mc 2)) me) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n18 mZ) (O.pow_mem ma 2)) (O.pow_mem mc 2)) (O.pow_mem me 2)) (O.pow_mem ml 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1076 mZ) (O.pow_mem ma 2)) (O.pow_mem mc 2)) (O.pow_mem me 2)) mp8) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n440 (O.pow_mem ma 2)) (O.pow_mem mc 3)) (O.pow_mem me 3)) mp8)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n18 (O.pow_mem ma 2)) (O.pow_mem mc 2)) (O.pow_mem me 3)) (O.pow_mem ml 2)) mp8)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n36 (O.pow_mem ma 2)) (O.pow_mem mc 2)) (O.pow_mem me 3)) (O.pow_mem mp8 2)) (O.pow_mem mt 2)))

theorem memloTail51W0m {O : ValuationSubring K} {a c l p6 p7 p8 p11 p14 I B X E : K}
    (ma : a∈O) (mc : c∈O) (ml : l∈O) (mp6 : p6∈O) (mp7 : p7∈O) (mp8 : p8∈O) (mp11 : p11∈O) (mp14 : p14∈O) (mI : I∈O) (mB : B∈O) (mX : X∈O) (mE : E∈O) :
    loTail51W0m a c l p6 p7 p8 p11 p14 I B X E ∈ O := by
  have n9 : (9:K)∈O := natCast_mem O.toSubring 9
  have n72 : (72:K)∈O := natCast_mem O.toSubring 72
  have n108 : (108:K)∈O := natCast_mem O.toSubring 108
  have n216 : (216:K)∈O := natCast_mem O.toSubring 216
  have n288 : (288:K)∈O := natCast_mem O.toSubring 288
  have n336 : (336:K)∈O := natCast_mem O.toSubring 336
  have n384 : (384:K)∈O := natCast_mem O.toSubring 384
  have n720 : (720:K)∈O := natCast_mem O.toSubring 720
  exact (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n9 (O.pow_mem mB 2)) mI) (O.pow_mem ma 2)) (O.pow_mem mc 2)) (O.pow_mem ml 2)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n720 (O.pow_mem mB 2)) mI) (O.pow_mem ma 2)) mc) mp11)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n216 (O.pow_mem mB 2)) mI) (O.pow_mem ma 2)) mc) mp14)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n384 (O.pow_mem mB 2)) mI) (O.pow_mem ma 2)) mc) mp6) mp8)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n108 (O.pow_mem mB 2)) mI) (O.pow_mem ma 2)) mc) (O.pow_mem mp7 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n336 (O.pow_mem mB 2)) mI) (O.pow_mem ma 2)) mc) mp8)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n288 mB) mI) mX) (O.pow_mem ma 2)) mc) mp8)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n72 mE) mI) (O.pow_mem ma 2)) mc) mp8))

theorem memloTail52W0m {O : ValuationSubring K} {a c l p7 t B X E Z M J : K}
    (ma : a∈O) (mc : c∈O) (ml : l∈O) (mp7 : p7∈O) (mt : t∈O) (mB : B∈O) (mX : X∈O) (mE : E∈O) (mZ : Z∈O) (mM : M∈O) (mJ : J∈O) :
    loTail52W0m a c l p7 t B X E Z M J ∈ O := by
  have n12 : (12:K)∈O := natCast_mem O.toSubring 12
  have n72 : (72:K)∈O := natCast_mem O.toSubring 72
  have n108 : (108:K)∈O := natCast_mem O.toSubring 108
  have n204 : (204:K)∈O := natCast_mem O.toSubring 204
  have n216 : (216:K)∈O := natCast_mem O.toSubring 216
  have n276 : (276:K)∈O := natCast_mem O.toSubring 276
  have n288 : (288:K)∈O := natCast_mem O.toSubring 288
  have n540 : (540:K)∈O := natCast_mem O.toSubring 540
  have n588 : (588:K)∈O := natCast_mem O.toSubring 588
  have n640 : (640:K)∈O := natCast_mem O.toSubring 640
  have n672 : (672:K)∈O := natCast_mem O.toSubring 672
  have n756 : (756:K)∈O := natCast_mem O.toSubring 756
  have n926 : (926:K)∈O := natCast_mem O.toSubring 926
  have n1524 : (1524:K)∈O := natCast_mem O.toSubring 1524
  have n1572 : (1572:K)∈O := natCast_mem O.toSubring 1572
  have n3736 : (3736:K)∈O := natCast_mem O.toSubring 3736
  have n4256 : (4256:K)∈O := natCast_mem O.toSubring 4256
  exact (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.neg_mem n672) (O.pow_mem mB 3)) mZ) (O.pow_mem ma 3)) mp7) mt) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n108 (O.pow_mem mB 2)) mM) (O.pow_mem ma 3)) mp7) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n216 (O.pow_mem mB 2)) mX) mZ) (O.pow_mem ma 3)) mp7) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n926 (O.pow_mem mB 2)) (O.pow_mem mZ 2)) (O.pow_mem ma 3)) ml) (O.pow_mem mt 3))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n756 mB) mE) mZ) (O.pow_mem ma 3)) mp7) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n72 mB) mJ) (O.pow_mem ma 3)) mp7) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n276 mB) mM) mX) (O.pow_mem ma 3)) mp7) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n588 mB) mM) mZ) (O.pow_mem ma 3)) ml) (O.pow_mem mt 3))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n540 mB) (O.pow_mem mX 2)) mZ) (O.pow_mem ma 3)) mp7) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n4256 mB) mX) (O.pow_mem mZ 2)) (O.pow_mem ma 3)) ml) (O.pow_mem mt 3))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n288 mE) mX) mZ) (O.pow_mem ma 3)) mp7) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1572 mE) (O.pow_mem mZ 2)) (O.pow_mem ma 3)) ml) (O.pow_mem mt 3))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1524 mE) (O.pow_mem mZ 2)) (O.pow_mem ma 2)) mc) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n204 mJ) mZ) (O.pow_mem ma 3)) ml) (O.pow_mem mt 3))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n12 (O.pow_mem mM 2)) (O.pow_mem ma 3)) ml) (O.pow_mem mt 3))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n640 mM) mX) mZ) (O.pow_mem ma 3)) ml) (O.pow_mem mt 3))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n3736 (O.pow_mem mX 2)) (O.pow_mem mZ 2)) (O.pow_mem ma 3)) ml) (O.pow_mem mt 3)))

theorem low5W0m (r : Remaining) (g : ScaledW0m h O η) :
    Reduces O (η^4*gLo5W0m (realInclusion m.a) (q68 h) (realInclusion m.lam) (W h) (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (realInclusion (r.m₂ 1)) (realInclusion (r.m₂ 2)) (realInclusion (r.f₃ 1)) (realInclusion (r.f₃ 2)) (k h) (k h)⁻¹ (X h) (δ (X h)) (V76 h) (δ (V76 h)) (δ (δ (V76 h)))) 0 := by
  rw [nLo5W0m]
  have re (y : ℝ) : realInclusion y∈O := g.co (y:ℂ)
  have mc : q68 h∈O := O.toSubring.mul_mem (g.co _) (g.co _)
  have low0 := smulW1f g.te (memloTail50W0m (re m.a) mc (re m.lam) (re r.K₀) (re (r.p₂ 0)) (re (r.p₂ 1)) (re (r.p₂ 2)) (re (r.m₂ 1)) (re (r.m₂ 2)) (re (r.f₃ 1)) (re (r.f₃ 2)) (as_member g.st) (as_member g.te) (as_member g.sk) g.mB g.mX g.mE g.mZ g.mM g.mJ)
  have low1 := smulW1f g.sk (memloTail51W0m (re m.a) mc (re m.lam) (re (r.p₂ 0)) (re (r.p₂ 1)) (re (r.p₂ 2)) (re (r.m₂ 2)) (re (r.f₃ 2)) (as_member g.sk) g.mB g.mX g.mE)
  have low2 := smulW1f g.st (memloTail52W0m (re m.a) mc (re m.lam) (re (r.p₂ 1)) (as_member g.st) g.mB g.mX g.mE g.mZ g.mM g.mJ)
  exact (saddW1f (saddW1f low0 low1) low2)

noncomputable def loTail60W0m {L : Type} [Field L] (a c l p6 p7 p8 p11 p14 p15 t e I B X Z M J : L) : L :=
  -18*B^2*Z*a^2*c*l^2 - 184*B^2*Z*a^2*c*p8*t^2 + 384*B^2*Z*a^2*p11 - 96*B^2*Z*a^2*p14 + 96*B^2*Z*a^2*p6*p8 + 12*B^2*Z*a^2*p7^2 + 192*B^2*Z*a^2*p8 - 24*B^2*Z*a*c*l*p8 - 72*B^2*Z*c*p8^2 + 36*B^2*a^2*c*e*l^2*p8 - 72*B^2*a^2*c*e*p8^2*t^2 + 216*B*I^2*a*c^2*p15 - 324*B*I^2*a*c^2*p7*p8 + 180*B*M*a^2*c*p8*t^2 - 2048*B*X*Z*a^2*c*p8*t^2 - 36*B*X*a^2*c*e*l^2*p8 + 144*B*X*a^2*c*e*p8^2*t^2 - 126*B*Z^2*a^2*l*p7*t^2 - 315*B*Z^2*a*c*p7 + 108*B*Z*a^2*c*e*l*p7 - 144*B*Z*a*c*e*p15 + 252*B*Z*a*c*e*p7*p8 - 18*I^2*a*c^3*e*l*p8 - 72*I^2*c^3*e*p8^2 - 24*J*a^2*c*p8*t^2 + 32*M*X*a^2*c*p8*t^2 - 108*M*Z*a*c*p7 + 1200*X^2*Z*a^2*c*p8*t^2 - 960*Z^3*a^2*c*t^4 + 12*Z^3*a^2*l^2*t^4 - 438*Z^3*a^2*p6*t^2 + 540*Z^3*a^2*t^2 + 33*Z^3*a*c*l*t^2 + 228*Z^3*c*p8*t^2 - 72*Z^2*a^2*c*e*l^2*t^2 + 84*Z^2*a^2*c*e*p6 + 660*Z^2*a^2*c*e*p8*t^4 - 228*Z^2*a^2*c*e + 57*Z^2*a*c^2*e*l - 120*Z^2*a*c*e*l*p8*t^2 - 210*Z^2*c^2*e*p8 - 12*Z*a^2*c*e^2*l^2*p8*t^2 - 96*Z*a^2*c*e^2*p11 + 48*Z*a^2*c*e^2*p14 - 240*Z*a^2*c*e^2*p6*p8 - 60*Z*a^2*c*e^2*p7^2 + 240*Z*a^2*c*e^2*p8 + 120*Z*a*c^2*e^2*l*p8 + 72*Z*c^2*e^2*p8^2

noncomputable def loTail61W0m {L : Type} [Field L] (c p8 I B : L) : L :=
  180*B^2*I*c^2*p8^2

noncomputable def loTail62W0m {L : Type} [Field L] (a c l p7 t B X E Z M J : L) : L :=
  828*B^2*Z^2*a^2*c*t + 84*B^2*Z^2*a^2*l^2*t - 344*B*M*Z*a^2*c*t + 108*B*M*Z*a^2*l^2*t - 120*B*X*Z^2*a^2*c*t - 144*B*X*Z^2*a^2*l^2*t + 243*B*Z^3*a*p7*t - 24*E*Z^2*a^2*l^2*t - 320*J*Z*a^2*c*t + 12*J*Z*a^2*l^2*t - 428*M^2*a^2*c*t + 12*M^2*a^2*l^2*t + 1728*M*X*Z*a^2*c*t - 168*M*X*Z*a^2*l^2*t + 72*M*Z^2*a*p7*t - 1792*X^2*Z^2*a^2*c*t + 96*X^2*Z^2*a^2*l^2*t + 558*Z^4*a^2*t^5 - 126*Z^4*a*l*t^3 + 63*Z^4*c*t

theorem nLo6W0m {L : Type} [Field L] (a c l w p6 p7 p8 p11 p14 p15 k t x d v p q e : L) :
    let I := e*k
    let B := e*w
    let X := e*x
    let E := e^2*d
    let Z := e*v
    let M := e^2*p
    let J := e^3*q
    e^4*gLo6W0m a c l w p6 p7 p8 p11 p14 p15 k t x d v p q=
    e*loTail60W0m a c l p6 p7 p8 p11 p14 p15 t e I B X Z M J +
    I*loTail61W0m c p8 I B +
    t*loTail62W0m a c l p7 t B X E Z M J := by
  intro I B X E Z M J
  unfold gLo6W0m loTail60W0m loTail61W0m loTail62W0m I B X E Z M J
  ring

theorem memloTail60W0m {O : ValuationSubring K} {a c l p6 p7 p8 p11 p14 p15 t e I B X Z M J : K}
    (ma : a∈O) (mc : c∈O) (ml : l∈O) (mp6 : p6∈O) (mp7 : p7∈O) (mp8 : p8∈O) (mp11 : p11∈O) (mp14 : p14∈O) (mp15 : p15∈O) (mt : t∈O) (me : e∈O) (mI : I∈O) (mB : B∈O) (mX : X∈O) (mZ : Z∈O) (mM : M∈O) (mJ : J∈O) :
    loTail60W0m a c l p6 p7 p8 p11 p14 p15 t e I B X Z M J ∈ O := by
  have n12 : (12:K)∈O := natCast_mem O.toSubring 12
  have n18 : (18:K)∈O := natCast_mem O.toSubring 18
  have n24 : (24:K)∈O := natCast_mem O.toSubring 24
  have n32 : (32:K)∈O := natCast_mem O.toSubring 32
  have n33 : (33:K)∈O := natCast_mem O.toSubring 33
  have n36 : (36:K)∈O := natCast_mem O.toSubring 36
  have n48 : (48:K)∈O := natCast_mem O.toSubring 48
  have n57 : (57:K)∈O := natCast_mem O.toSubring 57
  have n60 : (60:K)∈O := natCast_mem O.toSubring 60
  have n72 : (72:K)∈O := natCast_mem O.toSubring 72
  have n84 : (84:K)∈O := natCast_mem O.toSubring 84
  have n96 : (96:K)∈O := natCast_mem O.toSubring 96
  have n108 : (108:K)∈O := natCast_mem O.toSubring 108
  have n120 : (120:K)∈O := natCast_mem O.toSubring 120
  have n126 : (126:K)∈O := natCast_mem O.toSubring 126
  have n144 : (144:K)∈O := natCast_mem O.toSubring 144
  have n180 : (180:K)∈O := natCast_mem O.toSubring 180
  have n184 : (184:K)∈O := natCast_mem O.toSubring 184
  have n192 : (192:K)∈O := natCast_mem O.toSubring 192
  have n210 : (210:K)∈O := natCast_mem O.toSubring 210
  have n216 : (216:K)∈O := natCast_mem O.toSubring 216
  have n228 : (228:K)∈O := natCast_mem O.toSubring 228
  have n240 : (240:K)∈O := natCast_mem O.toSubring 240
  have n252 : (252:K)∈O := natCast_mem O.toSubring 252
  have n315 : (315:K)∈O := natCast_mem O.toSubring 315
  have n324 : (324:K)∈O := natCast_mem O.toSubring 324
  have n384 : (384:K)∈O := natCast_mem O.toSubring 384
  have n438 : (438:K)∈O := natCast_mem O.toSubring 438
  have n540 : (540:K)∈O := natCast_mem O.toSubring 540
  have n660 : (660:K)∈O := natCast_mem O.toSubring 660
  have n960 : (960:K)∈O := natCast_mem O.toSubring 960
  have n1200 : (1200:K)∈O := natCast_mem O.toSubring 1200
  have n2048 : (2048:K)∈O := natCast_mem O.toSubring 2048
  exact (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.neg_mem n18) (O.pow_mem mB 2)) mZ) (O.pow_mem ma 2)) mc) (O.pow_mem ml 2)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n184 (O.pow_mem mB 2)) mZ) (O.pow_mem ma 2)) mc) mp8) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n384 (O.pow_mem mB 2)) mZ) (O.pow_mem ma 2)) mp11)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n96 (O.pow_mem mB 2)) mZ) (O.pow_mem ma 2)) mp14)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n96 (O.pow_mem mB 2)) mZ) (O.pow_mem ma 2)) mp6) mp8)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n12 (O.pow_mem mB 2)) mZ) (O.pow_mem ma 2)) (O.pow_mem mp7 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n192 (O.pow_mem mB 2)) mZ) (O.pow_mem ma 2)) mp8)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n24 (O.pow_mem mB 2)) mZ) ma) mc) ml) mp8)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n72 (O.pow_mem mB 2)) mZ) mc) (O.pow_mem mp8 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n36 (O.pow_mem mB 2)) (O.pow_mem ma 2)) mc) me) (O.pow_mem ml 2)) mp8)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n72 (O.pow_mem mB 2)) (O.pow_mem ma 2)) mc) me) (O.pow_mem mp8 2)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n216 mB) (O.pow_mem mI 2)) ma) (O.pow_mem mc 2)) mp15)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n324 mB) (O.pow_mem mI 2)) ma) (O.pow_mem mc 2)) mp7) mp8)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n180 mB) mM) (O.pow_mem ma 2)) mc) mp8) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n2048 mB) mX) mZ) (O.pow_mem ma 2)) mc) mp8) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n36 mB) mX) (O.pow_mem ma 2)) mc) me) (O.pow_mem ml 2)) mp8)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n144 mB) mX) (O.pow_mem ma 2)) mc) me) (O.pow_mem mp8 2)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n126 mB) (O.pow_mem mZ 2)) (O.pow_mem ma 2)) ml) mp7) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n315 mB) (O.pow_mem mZ 2)) ma) mc) mp7)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n108 mB) mZ) (O.pow_mem ma 2)) mc) me) ml) mp7)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n144 mB) mZ) ma) mc) me) mp15)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n252 mB) mZ) ma) mc) me) mp7) mp8)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n18 (O.pow_mem mI 2)) ma) (O.pow_mem mc 3)) me) ml) mp8)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n72 (O.pow_mem mI 2)) (O.pow_mem mc 3)) me) (O.pow_mem mp8 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n24 mJ) (O.pow_mem ma 2)) mc) mp8) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n32 mM) mX) (O.pow_mem ma 2)) mc) mp8) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n108 mM) mZ) ma) mc) mp7)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1200 (O.pow_mem mX 2)) mZ) (O.pow_mem ma 2)) mc) mp8) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n960 (O.pow_mem mZ 3)) (O.pow_mem ma 2)) mc) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n12 (O.pow_mem mZ 3)) (O.pow_mem ma 2)) (O.pow_mem ml 2)) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n438 (O.pow_mem mZ 3)) (O.pow_mem ma 2)) mp6) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n540 (O.pow_mem mZ 3)) (O.pow_mem ma 2)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n33 (O.pow_mem mZ 3)) ma) mc) ml) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n228 (O.pow_mem mZ 3)) mc) mp8) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n72 (O.pow_mem mZ 2)) (O.pow_mem ma 2)) mc) me) (O.pow_mem ml 2)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n84 (O.pow_mem mZ 2)) (O.pow_mem ma 2)) mc) me) mp6)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n660 (O.pow_mem mZ 2)) (O.pow_mem ma 2)) mc) me) mp8) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n228 (O.pow_mem mZ 2)) (O.pow_mem ma 2)) mc) me)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n57 (O.pow_mem mZ 2)) ma) (O.pow_mem mc 2)) me) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n120 (O.pow_mem mZ 2)) ma) mc) me) ml) mp8) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n210 (O.pow_mem mZ 2)) (O.pow_mem mc 2)) me) mp8)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n12 mZ) (O.pow_mem ma 2)) mc) (O.pow_mem me 2)) (O.pow_mem ml 2)) mp8) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n96 mZ) (O.pow_mem ma 2)) mc) (O.pow_mem me 2)) mp11)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n48 mZ) (O.pow_mem ma 2)) mc) (O.pow_mem me 2)) mp14)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n240 mZ) (O.pow_mem ma 2)) mc) (O.pow_mem me 2)) mp6) mp8)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n60 mZ) (O.pow_mem ma 2)) mc) (O.pow_mem me 2)) (O.pow_mem mp7 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n240 mZ) (O.pow_mem ma 2)) mc) (O.pow_mem me 2)) mp8)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n120 mZ) ma) (O.pow_mem mc 2)) (O.pow_mem me 2)) ml) mp8)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n72 mZ) (O.pow_mem mc 2)) (O.pow_mem me 2)) (O.pow_mem mp8 2)))

theorem memloTail61W0m {O : ValuationSubring K} {c p8 I B : K}
    (mc : c∈O) (mp8 : p8∈O) (mI : I∈O) (mB : B∈O) :
    loTail61W0m c p8 I B ∈ O := by
  have n180 : (180:K)∈O := natCast_mem O.toSubring 180
  exact (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n180 (O.pow_mem mB 2)) mI) (O.pow_mem mc 2)) (O.pow_mem mp8 2))

theorem memloTail62W0m {O : ValuationSubring K} {a c l p7 t B X E Z M J : K}
    (ma : a∈O) (mc : c∈O) (ml : l∈O) (mp7 : p7∈O) (mt : t∈O) (mB : B∈O) (mX : X∈O) (mE : E∈O) (mZ : Z∈O) (mM : M∈O) (mJ : J∈O) :
    loTail62W0m a c l p7 t B X E Z M J ∈ O := by
  have n12 : (12:K)∈O := natCast_mem O.toSubring 12
  have n24 : (24:K)∈O := natCast_mem O.toSubring 24
  have n63 : (63:K)∈O := natCast_mem O.toSubring 63
  have n72 : (72:K)∈O := natCast_mem O.toSubring 72
  have n84 : (84:K)∈O := natCast_mem O.toSubring 84
  have n96 : (96:K)∈O := natCast_mem O.toSubring 96
  have n108 : (108:K)∈O := natCast_mem O.toSubring 108
  have n120 : (120:K)∈O := natCast_mem O.toSubring 120
  have n126 : (126:K)∈O := natCast_mem O.toSubring 126
  have n144 : (144:K)∈O := natCast_mem O.toSubring 144
  have n168 : (168:K)∈O := natCast_mem O.toSubring 168
  have n243 : (243:K)∈O := natCast_mem O.toSubring 243
  have n320 : (320:K)∈O := natCast_mem O.toSubring 320
  have n344 : (344:K)∈O := natCast_mem O.toSubring 344
  have n428 : (428:K)∈O := natCast_mem O.toSubring 428
  have n558 : (558:K)∈O := natCast_mem O.toSubring 558
  have n828 : (828:K)∈O := natCast_mem O.toSubring 828
  have n1728 : (1728:K)∈O := natCast_mem O.toSubring 1728
  have n1792 : (1792:K)∈O := natCast_mem O.toSubring 1792
  exact (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n828 (O.pow_mem mB 2)) (O.pow_mem mZ 2)) (O.pow_mem ma 2)) mc) mt) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n84 (O.pow_mem mB 2)) (O.pow_mem mZ 2)) (O.pow_mem ma 2)) (O.pow_mem ml 2)) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n344 mB) mM) mZ) (O.pow_mem ma 2)) mc) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n108 mB) mM) mZ) (O.pow_mem ma 2)) (O.pow_mem ml 2)) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n120 mB) mX) (O.pow_mem mZ 2)) (O.pow_mem ma 2)) mc) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n144 mB) mX) (O.pow_mem mZ 2)) (O.pow_mem ma 2)) (O.pow_mem ml 2)) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n243 mB) (O.pow_mem mZ 3)) ma) mp7) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n24 mE) (O.pow_mem mZ 2)) (O.pow_mem ma 2)) (O.pow_mem ml 2)) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n320 mJ) mZ) (O.pow_mem ma 2)) mc) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n12 mJ) mZ) (O.pow_mem ma 2)) (O.pow_mem ml 2)) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n428 (O.pow_mem mM 2)) (O.pow_mem ma 2)) mc) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n12 (O.pow_mem mM 2)) (O.pow_mem ma 2)) (O.pow_mem ml 2)) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1728 mM) mX) mZ) (O.pow_mem ma 2)) mc) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n168 mM) mX) mZ) (O.pow_mem ma 2)) (O.pow_mem ml 2)) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n72 mM) (O.pow_mem mZ 2)) ma) mp7) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1792 (O.pow_mem mX 2)) (O.pow_mem mZ 2)) (O.pow_mem ma 2)) mc) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n96 (O.pow_mem mX 2)) (O.pow_mem mZ 2)) (O.pow_mem ma 2)) (O.pow_mem ml 2)) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n558 (O.pow_mem mZ 4)) (O.pow_mem ma 2)) (O.pow_mem mt 5))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n126 (O.pow_mem mZ 4)) ma) ml) (O.pow_mem mt 3))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n63 (O.pow_mem mZ 4)) mc) mt))

theorem low6W0m (r : Remaining) (g : ScaledW0m h O η) :
    Reduces O (η^4*gLo6W0m (realInclusion m.a) (q68 h) (realInclusion m.lam) (W h) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (realInclusion (r.m₂ 2)) (realInclusion (r.f₃ 2)) (realInclusion (r.f₃ 3)) (k h) (k h)⁻¹ (X h) (δ (X h)) (V76 h) (δ (V76 h)) (δ (δ (V76 h)))) 0 := by
  rw [nLo6W0m]
  have re (y : ℝ) : realInclusion y∈O := g.co (y:ℂ)
  have mc : q68 h∈O := O.toSubring.mul_mem (g.co _) (g.co _)
  have low0 := smulW1f g.te (memloTail60W0m (re m.a) mc (re m.lam) (re (r.p₂ 0)) (re (r.p₂ 1)) (re (r.p₂ 2)) (re (r.m₂ 2)) (re (r.f₃ 2)) (re (r.f₃ 3)) (as_member g.st) (as_member g.te) (as_member g.sk) g.mB g.mX g.mZ g.mM g.mJ)
  have low1 := smulW1f g.sk (memloTail61W0m mc (re (r.p₂ 2)) (as_member g.sk) g.mB)
  have low2 := smulW1f g.st (memloTail62W0m (re m.a) mc (re m.lam) (re (r.p₂ 1)) (as_member g.st) g.mB g.mX g.mE g.mZ g.mM g.mJ)
  exact (saddW1f (saddW1f low0 low1) low2)


end QSR.Integration.Ord.AxisField.Lower
