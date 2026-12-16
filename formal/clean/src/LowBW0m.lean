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

noncomputable def loTail30W0m {L : Type} [Field L] (a l p5 p6 p7 p8 p11 p12 p14 p16 t e B X E Z M J : L) : L :=
  72*B^3*a^4*l*p7*t^2 + 72*B^2*X*a^4*l*p7*t^2 + 604*B^2*Z*a^4*l^2*t^4 + 9*B^2*a^4*e*l^4*t^2 - 60*B^2*a^4*e*l^2*p6 + 48*B^2*a^4*e*l^2 + 36*B^2*a^4*e*l*p5 + 384*B^2*a^4*e*p11*t^2 - 96*B^2*a^4*e*p14*t^2 - 24*B^2*a^4*e*p16 + 96*B^2*a^4*e*p6*p8*t^2 + 72*B*E*a^4*l*p7*t^2 - 192*B*M*a^4*l^2*t^4 - 348*B*M*a^4*p6*t^2 + 828*B*M*a^4*t^2 - 72*B*X^2*a^4*l*p7*t^2 - 1440*B*X*Z*a^4*l^2*t^4 - 6*B*X*a^4*e*l^4*t^2 + 60*B*X*a^4*e*l^2*p6 - 24*B*X*a^4*e*l^2 - 36*B*X*a^4*e*l*p5 - 768*B*X*a^4*e*p11*t^2 + 192*B*X*a^4*e*p14*t^2 + 24*B*X*a^4*e*p16 - 192*B*X*a^4*e*p6*p8*t^2 - 252*B*Z*a^4*e*l*p7*t^4 - 162*B*a^4*e^2*l*p7 + 54*B*a^4*e^2*p5*p7 - 60*E*Z*a^4*l^2*t^4 + 1464*E*Z*a^4*p6*t^2 - 1776*E*Z*a^4*t^2 - 12*E*a^4*e*l^2 - 24*J*a^4*l^2*t^4 + 24*J*a^4*p6*t^2 + 328*M*X*a^4*l^2*t^4 + 8*M*X*a^4*p6*t^2 - 104*M*X*a^4*t^2 + 36*M*a^4*e*l*p7*t^4 + 312*X^2*Z*a^4*l^2*t^4 - 48*X^2*a^4*e*l^2 + 216*X*Z*a^4*e*l*p7*t^4 + 24*Z^2*a^4*e*l^2*t^6 - 1230*Z^2*a^4*e*p6*t^4 - 3*Z*a^4*e^2*l^4*t^4 + 18*Z*a^4*e^2*l^2*p6*t^2 - 60*Z*a^4*e^2*l^2*t^2 - 144*Z*a^4*e^2*p12 + 240*Z*a^4*e^2*p6^2

noncomputable def loTail31W0m {L : Type} [Field L] (a p6 p9 p12 I B X E : L) : L :=
  -216*B^2*I*a^4*p12 + 264*B^2*I*a^4*p6^2 + 216*B^2*I*a^4*p6 + 576*B^2*I*a^4*p9 - 408*B^2*I*a^4 - 504*B*I*X*a^4*p6 + 672*B*I*X*a^4 - 120*E*I*a^4*p6 + 288*E*I*a^4 + 144*I*X^2*a^4

noncomputable def loTail32W0m {L : Type} [Field L] (a l t B X E F Z M : L) : L :=
  -392*B^4*a^4*l^2*t + 784*B^3*X*a^4*l^2*t - 624*B^2*E*a^4*l^2*t + 576*B^2*X^2*a^4*l^2*t + 1544*B*E*X*a^4*l^2*t - 72*B*F*a^4*l^2*t + 2256*B*M*Z*a^4*t^5 - 1200*B*X^3*a^4*l^2*t - 768*E*X^2*a^4*l^2*t - 7284*E*Z^2*a^4*t^5 + 48*F*X*a^4*l^2*t - 300*M^2*a^4*t^5 + 4312*M*X*Z*a^4*t^5 + 384*X^4*a^4*l^2*t

theorem nLo3W0m {L : Type} [Field L] (a l w p5 p6 p7 p8 p9 p11 p12 p14 p16 k t x d f v p q e : L) :
    let I := e*k
    let B := e*w
    let X := e*x
    let E := e^2*d
    let F := e^3*f
    let Z := e*v
    let M := e^2*p
    let J := e^3*q
    e^4*gLo3W0m a l w p5 p6 p7 p8 p9 p11 p12 p14 p16 k t x d f v p q=
    e*loTail30W0m a l p5 p6 p7 p8 p11 p12 p14 p16 t e B X E Z M J +
    I*loTail31W0m a p6 p9 p12 I B X E +
    t*loTail32W0m a l t B X E F Z M := by
  intro I B X E F Z M J
  unfold gLo3W0m loTail30W0m loTail31W0m loTail32W0m I B X E F Z M J
  ring

theorem memloTail30W0m {O : ValuationSubring K} {a l p5 p6 p7 p8 p11 p12 p14 p16 t e B X E Z M J : K}
    (ma : a∈O) (ml : l∈O) (mp5 : p5∈O) (mp6 : p6∈O) (mp7 : p7∈O) (mp8 : p8∈O) (mp11 : p11∈O) (mp12 : p12∈O) (mp14 : p14∈O) (mp16 : p16∈O) (mt : t∈O) (me : e∈O) (mB : B∈O) (mX : X∈O) (mE : E∈O) (mZ : Z∈O) (mM : M∈O) (mJ : J∈O) :
    loTail30W0m a l p5 p6 p7 p8 p11 p12 p14 p16 t e B X E Z M J ∈ O := by
  have n3 : (3:K)∈O := natCast_mem O.toSubring 3
  have n6 : (6:K)∈O := natCast_mem O.toSubring 6
  have n8 : (8:K)∈O := natCast_mem O.toSubring 8
  have n9 : (9:K)∈O := natCast_mem O.toSubring 9
  have n12 : (12:K)∈O := natCast_mem O.toSubring 12
  have n18 : (18:K)∈O := natCast_mem O.toSubring 18
  have n24 : (24:K)∈O := natCast_mem O.toSubring 24
  have n36 : (36:K)∈O := natCast_mem O.toSubring 36
  have n48 : (48:K)∈O := natCast_mem O.toSubring 48
  have n54 : (54:K)∈O := natCast_mem O.toSubring 54
  have n60 : (60:K)∈O := natCast_mem O.toSubring 60
  have n72 : (72:K)∈O := natCast_mem O.toSubring 72
  have n96 : (96:K)∈O := natCast_mem O.toSubring 96
  have n104 : (104:K)∈O := natCast_mem O.toSubring 104
  have n144 : (144:K)∈O := natCast_mem O.toSubring 144
  have n162 : (162:K)∈O := natCast_mem O.toSubring 162
  have n192 : (192:K)∈O := natCast_mem O.toSubring 192
  have n216 : (216:K)∈O := natCast_mem O.toSubring 216
  have n240 : (240:K)∈O := natCast_mem O.toSubring 240
  have n252 : (252:K)∈O := natCast_mem O.toSubring 252
  have n312 : (312:K)∈O := natCast_mem O.toSubring 312
  have n328 : (328:K)∈O := natCast_mem O.toSubring 328
  have n348 : (348:K)∈O := natCast_mem O.toSubring 348
  have n384 : (384:K)∈O := natCast_mem O.toSubring 384
  have n604 : (604:K)∈O := natCast_mem O.toSubring 604
  have n768 : (768:K)∈O := natCast_mem O.toSubring 768
  have n828 : (828:K)∈O := natCast_mem O.toSubring 828
  have n1230 : (1230:K)∈O := natCast_mem O.toSubring 1230
  have n1440 : (1440:K)∈O := natCast_mem O.toSubring 1440
  have n1464 : (1464:K)∈O := natCast_mem O.toSubring 1464
  have n1776 : (1776:K)∈O := natCast_mem O.toSubring 1776
  exact (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n72 (O.pow_mem mB 3)) (O.pow_mem ma 4)) ml) mp7) (O.pow_mem mt 2)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n72 (O.pow_mem mB 2)) mX) (O.pow_mem ma 4)) ml) mp7) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n604 (O.pow_mem mB 2)) mZ) (O.pow_mem ma 4)) (O.pow_mem ml 2)) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n9 (O.pow_mem mB 2)) (O.pow_mem ma 4)) me) (O.pow_mem ml 4)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n60 (O.pow_mem mB 2)) (O.pow_mem ma 4)) me) (O.pow_mem ml 2)) mp6)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n48 (O.pow_mem mB 2)) (O.pow_mem ma 4)) me) (O.pow_mem ml 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n36 (O.pow_mem mB 2)) (O.pow_mem ma 4)) me) ml) mp5)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n384 (O.pow_mem mB 2)) (O.pow_mem ma 4)) me) mp11) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n96 (O.pow_mem mB 2)) (O.pow_mem ma 4)) me) mp14) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n24 (O.pow_mem mB 2)) (O.pow_mem ma 4)) me) mp16)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n96 (O.pow_mem mB 2)) (O.pow_mem ma 4)) me) mp6) mp8) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n72 mB) mE) (O.pow_mem ma 4)) ml) mp7) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n192 mB) mM) (O.pow_mem ma 4)) (O.pow_mem ml 2)) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n348 mB) mM) (O.pow_mem ma 4)) mp6) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n828 mB) mM) (O.pow_mem ma 4)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n72 mB) (O.pow_mem mX 2)) (O.pow_mem ma 4)) ml) mp7) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1440 mB) mX) mZ) (O.pow_mem ma 4)) (O.pow_mem ml 2)) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n6 mB) mX) (O.pow_mem ma 4)) me) (O.pow_mem ml 4)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n60 mB) mX) (O.pow_mem ma 4)) me) (O.pow_mem ml 2)) mp6)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n24 mB) mX) (O.pow_mem ma 4)) me) (O.pow_mem ml 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n36 mB) mX) (O.pow_mem ma 4)) me) ml) mp5)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n768 mB) mX) (O.pow_mem ma 4)) me) mp11) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n192 mB) mX) (O.pow_mem ma 4)) me) mp14) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n24 mB) mX) (O.pow_mem ma 4)) me) mp16)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n192 mB) mX) (O.pow_mem ma 4)) me) mp6) mp8) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n252 mB) mZ) (O.pow_mem ma 4)) me) ml) mp7) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n162 mB) (O.pow_mem ma 4)) (O.pow_mem me 2)) ml) mp7)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n54 mB) (O.pow_mem ma 4)) (O.pow_mem me 2)) mp5) mp7)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n60 mE) mZ) (O.pow_mem ma 4)) (O.pow_mem ml 2)) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1464 mE) mZ) (O.pow_mem ma 4)) mp6) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1776 mE) mZ) (O.pow_mem ma 4)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n12 mE) (O.pow_mem ma 4)) me) (O.pow_mem ml 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n24 mJ) (O.pow_mem ma 4)) (O.pow_mem ml 2)) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n24 mJ) (O.pow_mem ma 4)) mp6) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n328 mM) mX) (O.pow_mem ma 4)) (O.pow_mem ml 2)) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n8 mM) mX) (O.pow_mem ma 4)) mp6) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n104 mM) mX) (O.pow_mem ma 4)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n36 mM) (O.pow_mem ma 4)) me) ml) mp7) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n312 (O.pow_mem mX 2)) mZ) (O.pow_mem ma 4)) (O.pow_mem ml 2)) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n48 (O.pow_mem mX 2)) (O.pow_mem ma 4)) me) (O.pow_mem ml 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n216 mX) mZ) (O.pow_mem ma 4)) me) ml) mp7) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n24 (O.pow_mem mZ 2)) (O.pow_mem ma 4)) me) (O.pow_mem ml 2)) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1230 (O.pow_mem mZ 2)) (O.pow_mem ma 4)) me) mp6) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n3 mZ) (O.pow_mem ma 4)) (O.pow_mem me 2)) (O.pow_mem ml 4)) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n18 mZ) (O.pow_mem ma 4)) (O.pow_mem me 2)) (O.pow_mem ml 2)) mp6) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n60 mZ) (O.pow_mem ma 4)) (O.pow_mem me 2)) (O.pow_mem ml 2)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n144 mZ) (O.pow_mem ma 4)) (O.pow_mem me 2)) mp12)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n240 mZ) (O.pow_mem ma 4)) (O.pow_mem me 2)) (O.pow_mem mp6 2)))

theorem memloTail31W0m {O : ValuationSubring K} {a p6 p9 p12 I B X E : K}
    (ma : a∈O) (mp6 : p6∈O) (mp9 : p9∈O) (mp12 : p12∈O) (mI : I∈O) (mB : B∈O) (mX : X∈O) (mE : E∈O) :
    loTail31W0m a p6 p9 p12 I B X E ∈ O := by
  have n120 : (120:K)∈O := natCast_mem O.toSubring 120
  have n144 : (144:K)∈O := natCast_mem O.toSubring 144
  have n216 : (216:K)∈O := natCast_mem O.toSubring 216
  have n264 : (264:K)∈O := natCast_mem O.toSubring 264
  have n288 : (288:K)∈O := natCast_mem O.toSubring 288
  have n408 : (408:K)∈O := natCast_mem O.toSubring 408
  have n504 : (504:K)∈O := natCast_mem O.toSubring 504
  have n576 : (576:K)∈O := natCast_mem O.toSubring 576
  have n672 : (672:K)∈O := natCast_mem O.toSubring 672
  exact (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.neg_mem n216) (O.pow_mem mB 2)) mI) (O.pow_mem ma 4)) mp12) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n264 (O.pow_mem mB 2)) mI) (O.pow_mem ma 4)) (O.pow_mem mp6 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n216 (O.pow_mem mB 2)) mI) (O.pow_mem ma 4)) mp6)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n576 (O.pow_mem mB 2)) mI) (O.pow_mem ma 4)) mp9)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n408 (O.pow_mem mB 2)) mI) (O.pow_mem ma 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n504 mB) mI) mX) (O.pow_mem ma 4)) mp6)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n672 mB) mI) mX) (O.pow_mem ma 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n120 mE) mI) (O.pow_mem ma 4)) mp6)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n288 mE) mI) (O.pow_mem ma 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n144 mI) (O.pow_mem mX 2)) (O.pow_mem ma 4)))

theorem memloTail32W0m {O : ValuationSubring K} {a l t B X E F Z M : K}
    (ma : a∈O) (ml : l∈O) (mt : t∈O) (mB : B∈O) (mX : X∈O) (mE : E∈O) (mF : F∈O) (mZ : Z∈O) (mM : M∈O) :
    loTail32W0m a l t B X E F Z M ∈ O := by
  have n48 : (48:K)∈O := natCast_mem O.toSubring 48
  have n72 : (72:K)∈O := natCast_mem O.toSubring 72
  have n300 : (300:K)∈O := natCast_mem O.toSubring 300
  have n384 : (384:K)∈O := natCast_mem O.toSubring 384
  have n392 : (392:K)∈O := natCast_mem O.toSubring 392
  have n576 : (576:K)∈O := natCast_mem O.toSubring 576
  have n624 : (624:K)∈O := natCast_mem O.toSubring 624
  have n768 : (768:K)∈O := natCast_mem O.toSubring 768
  have n784 : (784:K)∈O := natCast_mem O.toSubring 784
  have n1200 : (1200:K)∈O := natCast_mem O.toSubring 1200
  have n1544 : (1544:K)∈O := natCast_mem O.toSubring 1544
  have n2256 : (2256:K)∈O := natCast_mem O.toSubring 2256
  have n4312 : (4312:K)∈O := natCast_mem O.toSubring 4312
  have n7284 : (7284:K)∈O := natCast_mem O.toSubring 7284
  exact (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.neg_mem n392) (O.pow_mem mB 4)) (O.pow_mem ma 4)) (O.pow_mem ml 2)) mt) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n784 (O.pow_mem mB 3)) mX) (O.pow_mem ma 4)) (O.pow_mem ml 2)) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n624 (O.pow_mem mB 2)) mE) (O.pow_mem ma 4)) (O.pow_mem ml 2)) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n576 (O.pow_mem mB 2)) (O.pow_mem mX 2)) (O.pow_mem ma 4)) (O.pow_mem ml 2)) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1544 mB) mE) mX) (O.pow_mem ma 4)) (O.pow_mem ml 2)) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n72 mB) mF) (O.pow_mem ma 4)) (O.pow_mem ml 2)) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n2256 mB) mM) mZ) (O.pow_mem ma 4)) (O.pow_mem mt 5))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1200 mB) (O.pow_mem mX 3)) (O.pow_mem ma 4)) (O.pow_mem ml 2)) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n768 mE) (O.pow_mem mX 2)) (O.pow_mem ma 4)) (O.pow_mem ml 2)) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n7284 mE) (O.pow_mem mZ 2)) (O.pow_mem ma 4)) (O.pow_mem mt 5))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n48 mF) mX) (O.pow_mem ma 4)) (O.pow_mem ml 2)) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n300 (O.pow_mem mM 2)) (O.pow_mem ma 4)) (O.pow_mem mt 5))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n4312 mM) mX) mZ) (O.pow_mem ma 4)) (O.pow_mem mt 5))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n384 (O.pow_mem mX 4)) (O.pow_mem ma 4)) (O.pow_mem ml 2)) mt))

theorem low3W0m (r : Remaining) (g : ScaledW0m h O η) :
    Reduces O (η^4*gLo3W0m (realInclusion m.a) (realInclusion m.lam) (W h) (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (realInclusion (r.m₂ 0)) (realInclusion (r.m₂ 2)) (realInclusion (r.f₃ 0)) (realInclusion (r.f₃ 2)) (realInclusion r.n₂) (k h) (k h)⁻¹ (X h) (δ (X h)) (δ (δ (X h))) (V76 h) (δ (V76 h)) (δ (δ (V76 h)))) 0 := by
  rw [nLo3W0m]
  have re (y : ℝ) : realInclusion y∈O := g.co (y:ℂ)
  have low0 := smulW1f g.te (memloTail30W0m (re m.a) (re m.lam) (re r.K₀) (re (r.p₂ 0)) (re (r.p₂ 1)) (re (r.p₂ 2)) (re (r.m₂ 2)) (re (r.f₃ 0)) (re (r.f₃ 2)) (re r.n₂) (as_member g.st) (as_member g.te) g.mB g.mX g.mE g.mZ g.mM g.mJ)
  have low1 := smulW1f g.sk (memloTail31W0m (re m.a) (re (r.p₂ 0)) (re (r.m₂ 0)) (re (r.f₃ 0)) (as_member g.sk) g.mB g.mX g.mE)
  have low2 := smulW1f g.st (memloTail32W0m (re m.a) (re m.lam) (as_member g.st) g.mB g.mX g.mE g.mF g.mZ g.mM)
  exact (saddW1f (saddW1f low0 low1) low2)

noncomputable def loTail40W0m {L : Type} [Field L] (a c l p5 p6 p7 p8 p9 p10 p13 p15 t e I B X E Z M J : L) : L :=
  276*B^3*a^3*c*p7 + 72*B^2*X*a^3*c*p7 + 296*B^2*Z*a^4*p6*t^2 - 2024*B^2*Z*a^4*t^2 - 1352*B^2*Z*a^3*c*l*t^2 + 12*B^2*a^4*e*p7^2*t^2 + 192*B^2*a^4*e*p8*t^2 - 60*B^2*a^3*c^2*e*l - 72*B^2*a^3*c*e*l*p8*t^2 + 360*B*E*a^3*c*p7 + 648*B*I^2*a^3*c*p10 - 216*B*I^2*a^3*c*p13 + 450*B*I^2*a^3*c*p6*p7 + 36*B*I^2*a^3*c*p7 + 336*B*M*a^3*c*l*t^2 + 3616*B*X*Z*a^4*p6*t^2 - 3408*B*X*Z*a^4*t^2 - 2080*B*X*Z*a^3*c*l*t^2 + 84*B*X*a^4*e*p7^2*t^2 - 384*B*X*a^4*e*p8*t^2 - 56*B*X*a^3*c^2*e*l + 336*B*X*a^3*c*e*l*p8*t^2 - 1254*B*Z*a^3*c*e*p7*t^2 + 336*B*a^3*c^2*e^2*p7 + 27*B*a^3*c*e^2*l^2*p7 - 72*B*a^3*c*e^2*p15*t^2 + 270*B*a^3*c*e^2*p7*p8*t^2 - 432*E*X*a^3*c*p7 - 1620*E*Z*a^3*c*l*t^2 + 12*E*a^3*c^2*e*l + 48*E*a^3*c*e*l*p8*t^2 - 108*I^2*X*a^3*c*p7 - 30*I^2*a^3*c^2*e*l*p6 + 48*I^2*a^3*c^2*e*l + 72*I^2*a^3*c^2*e*p5 - 84*J*a^4*t^2 - 24*J*a^3*c*l*t^2 - 452*M*X*a^3*c*l*t^2 - 108*M*a^3*c*e*p7*t^2 - 2136*X^2*Z*a^4*p6*t^2 + 2832*X^2*Z*a^4*t^2 + 2484*X^2*Z*a^3*c*l*t^2 + 76*X^2*a^3*c^2*e*l - 192*X^2*a^3*c*e*l*p8*t^2 + 552*X*Z*a^3*c*e*p7*t^2 + 48*X*a^3*c^2*e^2*p7 + 144*X*a^3*c*e^2*p15*t^2 - 288*X*a^3*c*e^2*p7*p8*t^2 + 3534*Z^3*a^4*t^8 + 1224*Z^2*a^4*e*t^4 + 1849*Z^2*a^3*c*e*l*t^4 - 336*Z*a^4*e^2*p6 + 54*Z*a^4*e^2*p7^2*t^4 + 384*Z*a^4*e^2*p9 + 240*Z*a^4*e^2 - 814*Z*a^3*c^2*e^2*l*t^2 + 21*Z*a^3*c*e^2*l^3*t^2 - 120*Z*a^3*c*e^2*l*p6 + 48*Z*a^3*c*e^2*l*p8*t^4 + 132*Z*a^3*c*e^2*l - 60*Z*a^3*c*e^2*p5 - 20*a^3*c^3*e^3*l - 9*a^3*c^2*e^3*l^3 - 36*a^3*c^2*e^3*l*p8*t^2

noncomputable def loTail41W0m {L : Type} [Field L] (a c l p5 p6 I B X : L) : L :=
  -48*B^2*I*a^3*c*l*p6 + 48*B^2*I*a^3*c*l - 72*B^2*I*a^3*c*p5 + 36*B*I*X*a^3*c*l

noncomputable def loTail42W0m {L : Type} [Field L] (a t B X Z J : L) : L :=
  -7890*B^2*Z^2*a^4*t^5 - 22140*B*X*Z^2*a^4*t^5 - 1092*J*Z*a^4*t^5 + 13208*X^2*Z^2*a^4*t^5

theorem nLo4W0m {L : Type} [Field L] (a c l w p5 p6 p7 p8 p9 p10 p13 p15 k t x d v p q e : L) :
    let I := e*k
    let B := e*w
    let X := e*x
    let E := e^2*d
    let Z := e*v
    let M := e^2*p
    let J := e^3*q
    e^4*gLo4W0m a c l w p5 p6 p7 p8 p9 p10 p13 p15 k t x d v p q=
    e*loTail40W0m a c l p5 p6 p7 p8 p9 p10 p13 p15 t e I B X E Z M J +
    I*loTail41W0m a c l p5 p6 I B X +
    t*loTail42W0m a t B X Z J := by
  intro I B X E Z M J
  unfold gLo4W0m loTail40W0m loTail41W0m loTail42W0m I B X E Z M J
  ring

theorem memloTail40W0m {O : ValuationSubring K} {a c l p5 p6 p7 p8 p9 p10 p13 p15 t e I B X E Z M J : K}
    (ma : a∈O) (mc : c∈O) (ml : l∈O) (mp5 : p5∈O) (mp6 : p6∈O) (mp7 : p7∈O) (mp8 : p8∈O) (mp9 : p9∈O) (mp10 : p10∈O) (mp13 : p13∈O) (mp15 : p15∈O) (mt : t∈O) (me : e∈O) (mI : I∈O) (mB : B∈O) (mX : X∈O) (mE : E∈O) (mZ : Z∈O) (mM : M∈O) (mJ : J∈O) :
    loTail40W0m a c l p5 p6 p7 p8 p9 p10 p13 p15 t e I B X E Z M J ∈ O := by
  have n9 : (9:K)∈O := natCast_mem O.toSubring 9
  have n12 : (12:K)∈O := natCast_mem O.toSubring 12
  have n20 : (20:K)∈O := natCast_mem O.toSubring 20
  have n21 : (21:K)∈O := natCast_mem O.toSubring 21
  have n24 : (24:K)∈O := natCast_mem O.toSubring 24
  have n27 : (27:K)∈O := natCast_mem O.toSubring 27
  have n30 : (30:K)∈O := natCast_mem O.toSubring 30
  have n36 : (36:K)∈O := natCast_mem O.toSubring 36
  have n48 : (48:K)∈O := natCast_mem O.toSubring 48
  have n54 : (54:K)∈O := natCast_mem O.toSubring 54
  have n56 : (56:K)∈O := natCast_mem O.toSubring 56
  have n60 : (60:K)∈O := natCast_mem O.toSubring 60
  have n72 : (72:K)∈O := natCast_mem O.toSubring 72
  have n76 : (76:K)∈O := natCast_mem O.toSubring 76
  have n84 : (84:K)∈O := natCast_mem O.toSubring 84
  have n108 : (108:K)∈O := natCast_mem O.toSubring 108
  have n120 : (120:K)∈O := natCast_mem O.toSubring 120
  have n132 : (132:K)∈O := natCast_mem O.toSubring 132
  have n144 : (144:K)∈O := natCast_mem O.toSubring 144
  have n192 : (192:K)∈O := natCast_mem O.toSubring 192
  have n216 : (216:K)∈O := natCast_mem O.toSubring 216
  have n240 : (240:K)∈O := natCast_mem O.toSubring 240
  have n270 : (270:K)∈O := natCast_mem O.toSubring 270
  have n276 : (276:K)∈O := natCast_mem O.toSubring 276
  have n288 : (288:K)∈O := natCast_mem O.toSubring 288
  have n296 : (296:K)∈O := natCast_mem O.toSubring 296
  have n336 : (336:K)∈O := natCast_mem O.toSubring 336
  have n360 : (360:K)∈O := natCast_mem O.toSubring 360
  have n384 : (384:K)∈O := natCast_mem O.toSubring 384
  have n432 : (432:K)∈O := natCast_mem O.toSubring 432
  have n450 : (450:K)∈O := natCast_mem O.toSubring 450
  have n452 : (452:K)∈O := natCast_mem O.toSubring 452
  have n552 : (552:K)∈O := natCast_mem O.toSubring 552
  have n648 : (648:K)∈O := natCast_mem O.toSubring 648
  have n814 : (814:K)∈O := natCast_mem O.toSubring 814
  have n1224 : (1224:K)∈O := natCast_mem O.toSubring 1224
  have n1254 : (1254:K)∈O := natCast_mem O.toSubring 1254
  have n1352 : (1352:K)∈O := natCast_mem O.toSubring 1352
  have n1620 : (1620:K)∈O := natCast_mem O.toSubring 1620
  have n1849 : (1849:K)∈O := natCast_mem O.toSubring 1849
  have n2024 : (2024:K)∈O := natCast_mem O.toSubring 2024
  have n2080 : (2080:K)∈O := natCast_mem O.toSubring 2080
  have n2136 : (2136:K)∈O := natCast_mem O.toSubring 2136
  have n2484 : (2484:K)∈O := natCast_mem O.toSubring 2484
  have n2832 : (2832:K)∈O := natCast_mem O.toSubring 2832
  have n3408 : (3408:K)∈O := natCast_mem O.toSubring 3408
  have n3534 : (3534:K)∈O := natCast_mem O.toSubring 3534
  have n3616 : (3616:K)∈O := natCast_mem O.toSubring 3616
  exact (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n276 (O.pow_mem mB 3)) (O.pow_mem ma 3)) mc) mp7) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n72 (O.pow_mem mB 2)) mX) (O.pow_mem ma 3)) mc) mp7)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n296 (O.pow_mem mB 2)) mZ) (O.pow_mem ma 4)) mp6) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n2024 (O.pow_mem mB 2)) mZ) (O.pow_mem ma 4)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1352 (O.pow_mem mB 2)) mZ) (O.pow_mem ma 3)) mc) ml) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n12 (O.pow_mem mB 2)) (O.pow_mem ma 4)) me) (O.pow_mem mp7 2)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n192 (O.pow_mem mB 2)) (O.pow_mem ma 4)) me) mp8) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n60 (O.pow_mem mB 2)) (O.pow_mem ma 3)) (O.pow_mem mc 2)) me) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n72 (O.pow_mem mB 2)) (O.pow_mem ma 3)) mc) me) ml) mp8) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n360 mB) mE) (O.pow_mem ma 3)) mc) mp7)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n648 mB) (O.pow_mem mI 2)) (O.pow_mem ma 3)) mc) mp10)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n216 mB) (O.pow_mem mI 2)) (O.pow_mem ma 3)) mc) mp13)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n450 mB) (O.pow_mem mI 2)) (O.pow_mem ma 3)) mc) mp6) mp7)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n36 mB) (O.pow_mem mI 2)) (O.pow_mem ma 3)) mc) mp7)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n336 mB) mM) (O.pow_mem ma 3)) mc) ml) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n3616 mB) mX) mZ) (O.pow_mem ma 4)) mp6) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n3408 mB) mX) mZ) (O.pow_mem ma 4)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n2080 mB) mX) mZ) (O.pow_mem ma 3)) mc) ml) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n84 mB) mX) (O.pow_mem ma 4)) me) (O.pow_mem mp7 2)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n384 mB) mX) (O.pow_mem ma 4)) me) mp8) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n56 mB) mX) (O.pow_mem ma 3)) (O.pow_mem mc 2)) me) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n336 mB) mX) (O.pow_mem ma 3)) mc) me) ml) mp8) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1254 mB) mZ) (O.pow_mem ma 3)) mc) me) mp7) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n336 mB) (O.pow_mem ma 3)) (O.pow_mem mc 2)) (O.pow_mem me 2)) mp7)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n27 mB) (O.pow_mem ma 3)) mc) (O.pow_mem me 2)) (O.pow_mem ml 2)) mp7)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n72 mB) (O.pow_mem ma 3)) mc) (O.pow_mem me 2)) mp15) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n270 mB) (O.pow_mem ma 3)) mc) (O.pow_mem me 2)) mp7) mp8) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n432 mE) mX) (O.pow_mem ma 3)) mc) mp7)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1620 mE) mZ) (O.pow_mem ma 3)) mc) ml) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n12 mE) (O.pow_mem ma 3)) (O.pow_mem mc 2)) me) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n48 mE) (O.pow_mem ma 3)) mc) me) ml) mp8) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n108 (O.pow_mem mI 2)) mX) (O.pow_mem ma 3)) mc) mp7)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n30 (O.pow_mem mI 2)) (O.pow_mem ma 3)) (O.pow_mem mc 2)) me) ml) mp6)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n48 (O.pow_mem mI 2)) (O.pow_mem ma 3)) (O.pow_mem mc 2)) me) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n72 (O.pow_mem mI 2)) (O.pow_mem ma 3)) (O.pow_mem mc 2)) me) mp5)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n84 mJ) (O.pow_mem ma 4)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n24 mJ) (O.pow_mem ma 3)) mc) ml) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n452 mM) mX) (O.pow_mem ma 3)) mc) ml) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n108 mM) (O.pow_mem ma 3)) mc) me) mp7) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n2136 (O.pow_mem mX 2)) mZ) (O.pow_mem ma 4)) mp6) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n2832 (O.pow_mem mX 2)) mZ) (O.pow_mem ma 4)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n2484 (O.pow_mem mX 2)) mZ) (O.pow_mem ma 3)) mc) ml) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n76 (O.pow_mem mX 2)) (O.pow_mem ma 3)) (O.pow_mem mc 2)) me) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n192 (O.pow_mem mX 2)) (O.pow_mem ma 3)) mc) me) ml) mp8) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n552 mX) mZ) (O.pow_mem ma 3)) mc) me) mp7) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n48 mX) (O.pow_mem ma 3)) (O.pow_mem mc 2)) (O.pow_mem me 2)) mp7)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n144 mX) (O.pow_mem ma 3)) mc) (O.pow_mem me 2)) mp15) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n288 mX) (O.pow_mem ma 3)) mc) (O.pow_mem me 2)) mp7) mp8) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n3534 (O.pow_mem mZ 3)) (O.pow_mem ma 4)) (O.pow_mem mt 8))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1224 (O.pow_mem mZ 2)) (O.pow_mem ma 4)) me) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1849 (O.pow_mem mZ 2)) (O.pow_mem ma 3)) mc) me) ml) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n336 mZ) (O.pow_mem ma 4)) (O.pow_mem me 2)) mp6)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n54 mZ) (O.pow_mem ma 4)) (O.pow_mem me 2)) (O.pow_mem mp7 2)) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n384 mZ) (O.pow_mem ma 4)) (O.pow_mem me 2)) mp9)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n240 mZ) (O.pow_mem ma 4)) (O.pow_mem me 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n814 mZ) (O.pow_mem ma 3)) (O.pow_mem mc 2)) (O.pow_mem me 2)) ml) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n21 mZ) (O.pow_mem ma 3)) mc) (O.pow_mem me 2)) (O.pow_mem ml 3)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n120 mZ) (O.pow_mem ma 3)) mc) (O.pow_mem me 2)) ml) mp6)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n48 mZ) (O.pow_mem ma 3)) mc) (O.pow_mem me 2)) ml) mp8) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n132 mZ) (O.pow_mem ma 3)) mc) (O.pow_mem me 2)) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n60 mZ) (O.pow_mem ma 3)) mc) (O.pow_mem me 2)) mp5)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n20 (O.pow_mem ma 3)) (O.pow_mem mc 3)) (O.pow_mem me 3)) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n9 (O.pow_mem ma 3)) (O.pow_mem mc 2)) (O.pow_mem me 3)) (O.pow_mem ml 3))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n36 (O.pow_mem ma 3)) (O.pow_mem mc 2)) (O.pow_mem me 3)) ml) mp8) (O.pow_mem mt 2)))

theorem memloTail41W0m {O : ValuationSubring K} {a c l p5 p6 I B X : K}
    (ma : a∈O) (mc : c∈O) (ml : l∈O) (mp5 : p5∈O) (mp6 : p6∈O) (mI : I∈O) (mB : B∈O) (mX : X∈O) :
    loTail41W0m a c l p5 p6 I B X ∈ O := by
  have n36 : (36:K)∈O := natCast_mem O.toSubring 36
  have n48 : (48:K)∈O := natCast_mem O.toSubring 48
  have n72 : (72:K)∈O := natCast_mem O.toSubring 72
  exact (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.neg_mem n48) (O.pow_mem mB 2)) mI) (O.pow_mem ma 3)) mc) ml) mp6) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n48 (O.pow_mem mB 2)) mI) (O.pow_mem ma 3)) mc) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n72 (O.pow_mem mB 2)) mI) (O.pow_mem ma 3)) mc) mp5)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n36 mB) mI) mX) (O.pow_mem ma 3)) mc) ml))

theorem memloTail42W0m {O : ValuationSubring K} {a t B X Z J : K}
    (ma : a∈O) (mt : t∈O) (mB : B∈O) (mX : X∈O) (mZ : Z∈O) (mJ : J∈O) :
    loTail42W0m a t B X Z J ∈ O := by
  have n1092 : (1092:K)∈O := natCast_mem O.toSubring 1092
  have n7890 : (7890:K)∈O := natCast_mem O.toSubring 7890
  have n13208 : (13208:K)∈O := natCast_mem O.toSubring 13208
  have n22140 : (22140:K)∈O := natCast_mem O.toSubring 22140
  exact (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.neg_mem n7890) (O.pow_mem mB 2)) (O.pow_mem mZ 2)) (O.pow_mem ma 4)) (O.pow_mem mt 5)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n22140 mB) mX) (O.pow_mem mZ 2)) (O.pow_mem ma 4)) (O.pow_mem mt 5))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1092 mJ) mZ) (O.pow_mem ma 4)) (O.pow_mem mt 5))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n13208 (O.pow_mem mX 2)) (O.pow_mem mZ 2)) (O.pow_mem ma 4)) (O.pow_mem mt 5)))

theorem low4W0m (r : Remaining) (g : ScaledW0m h O η) :
    Reduces O (η^4*gLo4W0m (realInclusion m.a) (q68 h) (realInclusion m.lam) (W h) (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (realInclusion (r.m₂ 0)) (realInclusion (r.m₂ 1)) (realInclusion (r.f₃ 1)) (realInclusion (r.f₃ 3)) (k h) (k h)⁻¹ (X h) (δ (X h)) (V76 h) (δ (V76 h)) (δ (δ (V76 h)))) 0 := by
  rw [nLo4W0m]
  have re (y : ℝ) : realInclusion y∈O := g.co (y:ℂ)
  have mc : q68 h∈O := O.toSubring.mul_mem (g.co _) (g.co _)
  have low0 := smulW1f g.te (memloTail40W0m (re m.a) mc (re m.lam) (re r.K₀) (re (r.p₂ 0)) (re (r.p₂ 1)) (re (r.p₂ 2)) (re (r.m₂ 0)) (re (r.m₂ 1)) (re (r.f₃ 1)) (re (r.f₃ 3)) (as_member g.st) (as_member g.te) (as_member g.sk) g.mB g.mX g.mE g.mZ g.mM g.mJ)
  have low1 := smulW1f g.sk (memloTail41W0m (re m.a) mc (re m.lam) (re r.K₀) (re (r.p₂ 0)) (as_member g.sk) g.mB g.mX)
  have low2 := smulW1f g.st (memloTail42W0m (re m.a) (as_member g.st) g.mB g.mX g.mZ g.mJ)
  exact (saddW1f (saddW1f low0 low1) low2)


end QSR.Integration.Ord.AxisField.Lower
