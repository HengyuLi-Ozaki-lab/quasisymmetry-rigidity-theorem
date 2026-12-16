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

noncomputable def loTail00W0m {L : Type} [Field L] (a c l p6 p7 p8 p9 p12 t e B X E Z M J : L) : L :=
  1224*B^2*Z*a^6*t^8 + 95*B^2*a^8*e*t^10 - 262*B^2*a^7*e*l*t^8 - 740*B^2*a^6*c*e*t^6 + 248*B^2*a^6*e*l^2*t^6 + 44*B^2*a^6*e*p6*t^4 - 76*B^2*a^6*e*t^4 - 372*B*M*a^6*t^8 - 9264*B*X*Z*a^6*t^8 - 970*B*X*a^8*e*t^10 + 1784*B*X*a^7*e*l*t^8 + 6360*B*X*a^6*c*e*t^6 - 952*B*X*a^6*e*l^2*t^6 + 860*B*X*a^6*e*p6*t^4 + 27*B*a^7*e^2*p7*t^8 - 54*B*a^6*e^2*l*p7*t^6 - 1236*E*Z*a^6*t^8 + 12*E*a^8*e*t^10 - 12*E*a^7*e*l*t^8 + 788*E*a^6*c*e*t^6 + 12*E*a^6*e*l^2*t^6 + 216*E*a^6*e*p6*t^4 - 276*E*a^6*e*t^4 - 12*J*a^6*t^8 + 1728*M*X*a^6*t^8 + 11728*X^2*Z*a^6*t^8 + 3368*X^2*a^8*e*t^10 - 3504*X^2*a^7*e*l*t^8 - 6224*X^2*a^6*c*e*t^6 + 1096*X^2*a^6*e*l^2*t^6 - 856*X^2*a^6*e*p6*t^4 - 558*X*a^7*e^2*p7*t^8 + 216*X*a^6*e^2*l*p7*t^6 - 12*Z^2*a^6*e*t^10 - 21*Z*a^8*e^2*t^12 + 66*Z*a^7*e^2*l*t^10 - 144*Z*a^6*c*e^2*t^8 - 72*Z*a^6*e^2*l^2*t^8 + 54*Z*a^6*e^2*p6*t^6 - 132*Z*a^6*e^2*t^6 + 6*a^10*e^3*t^14 - 24*a^9*e^3*l*t^12 + 55*a^8*c*e^3*t^10 + 36*a^8*e^3*l^2*t^10 + 30*a^8*e^3*p6*t^8 - 149*a^7*c*e^3*l*t^8 - 24*a^7*e^3*l^3*t^8 - 60*a^7*e^3*l*p6*t^6 + 212*a^6*c^2*e^3*t^6 + 136*a^6*c*e^3*l^2*t^6 + 100*a^6*c*e^3*p6*t^4 - 12*a^6*c*e^3*p8*t^8 + 4*a^6*c*e^3*t^4 + 6*a^6*e^3*l^4*t^6 + 30*a^6*e^3*l^2*p6*t^4 + 72*a^6*e^3*p12*t^2 + 24*a^6*e^3*p6^2*t^2 - 192*a^6*e^3*p6*t^2 + 54*a^6*e^3*p7^2*t^6 - 192*a^6*e^3*p9*t^2

noncomputable def loTail02W0m {L : Type} [Field L] (a t B X E F G : L) : L :=
  -984*B^4*a^6*t^5 + 6160*B^3*X*a^6*t^5 - 776*B^2*E*a^6*t^5 + 1032*B^2*X^2*a^6*t^5 + 7688*B*E*X*a^6*t^5 + 576*B*F*a^6*t^5 - 16288*B*X^3*a^6*t^5 + 576*E^2*a^6*t^5 - 6352*E*X^2*a^6*t^5 - 1616*F*X*a^6*t^5 + 144*G*a^6*t^5 + 6528*X^4*a^6*t^5

theorem nLo0W0m {L : Type} [Field L] (a c l w p6 p7 p8 p9 p12 t x d f g v p q e : L) :
    let B := e*w
    let X := e*x
    let E := e^2*d
    let F := e^3*f
    let G := e^4*g
    let Z := e*v
    let M := e^2*p
    let J := e^3*q
    e^4*gLo0W0m a c l w p6 p7 p8 p9 p12 t x d f g v p q=
    e*loTail00W0m a c l p6 p7 p8 p9 p12 t e B X E Z M J +
    t*loTail02W0m a t B X E F G := by
  intro B X E F G Z M J
  unfold gLo0W0m loTail00W0m loTail02W0m B X E F G Z M J
  ring

theorem memloTail00W0m {O : ValuationSubring K} {a c l p6 p7 p8 p9 p12 t e B X E Z M J : K}
    (ma : a∈O) (mc : c∈O) (ml : l∈O) (mp6 : p6∈O) (mp7 : p7∈O) (mp8 : p8∈O) (mp9 : p9∈O) (mp12 : p12∈O) (mt : t∈O) (me : e∈O) (mB : B∈O) (mX : X∈O) (mE : E∈O) (mZ : Z∈O) (mM : M∈O) (mJ : J∈O) :
    loTail00W0m a c l p6 p7 p8 p9 p12 t e B X E Z M J ∈ O := by
  have n4 : (4:K)∈O := natCast_mem O.toSubring 4
  have n6 : (6:K)∈O := natCast_mem O.toSubring 6
  have n12 : (12:K)∈O := natCast_mem O.toSubring 12
  have n21 : (21:K)∈O := natCast_mem O.toSubring 21
  have n24 : (24:K)∈O := natCast_mem O.toSubring 24
  have n27 : (27:K)∈O := natCast_mem O.toSubring 27
  have n30 : (30:K)∈O := natCast_mem O.toSubring 30
  have n36 : (36:K)∈O := natCast_mem O.toSubring 36
  have n44 : (44:K)∈O := natCast_mem O.toSubring 44
  have n54 : (54:K)∈O := natCast_mem O.toSubring 54
  have n55 : (55:K)∈O := natCast_mem O.toSubring 55
  have n60 : (60:K)∈O := natCast_mem O.toSubring 60
  have n66 : (66:K)∈O := natCast_mem O.toSubring 66
  have n72 : (72:K)∈O := natCast_mem O.toSubring 72
  have n76 : (76:K)∈O := natCast_mem O.toSubring 76
  have n95 : (95:K)∈O := natCast_mem O.toSubring 95
  have n100 : (100:K)∈O := natCast_mem O.toSubring 100
  have n132 : (132:K)∈O := natCast_mem O.toSubring 132
  have n136 : (136:K)∈O := natCast_mem O.toSubring 136
  have n144 : (144:K)∈O := natCast_mem O.toSubring 144
  have n149 : (149:K)∈O := natCast_mem O.toSubring 149
  have n192 : (192:K)∈O := natCast_mem O.toSubring 192
  have n212 : (212:K)∈O := natCast_mem O.toSubring 212
  have n216 : (216:K)∈O := natCast_mem O.toSubring 216
  have n248 : (248:K)∈O := natCast_mem O.toSubring 248
  have n262 : (262:K)∈O := natCast_mem O.toSubring 262
  have n276 : (276:K)∈O := natCast_mem O.toSubring 276
  have n372 : (372:K)∈O := natCast_mem O.toSubring 372
  have n558 : (558:K)∈O := natCast_mem O.toSubring 558
  have n740 : (740:K)∈O := natCast_mem O.toSubring 740
  have n788 : (788:K)∈O := natCast_mem O.toSubring 788
  have n856 : (856:K)∈O := natCast_mem O.toSubring 856
  have n860 : (860:K)∈O := natCast_mem O.toSubring 860
  have n952 : (952:K)∈O := natCast_mem O.toSubring 952
  have n970 : (970:K)∈O := natCast_mem O.toSubring 970
  have n1096 : (1096:K)∈O := natCast_mem O.toSubring 1096
  have n1224 : (1224:K)∈O := natCast_mem O.toSubring 1224
  have n1236 : (1236:K)∈O := natCast_mem O.toSubring 1236
  have n1728 : (1728:K)∈O := natCast_mem O.toSubring 1728
  have n1784 : (1784:K)∈O := natCast_mem O.toSubring 1784
  have n3368 : (3368:K)∈O := natCast_mem O.toSubring 3368
  have n3504 : (3504:K)∈O := natCast_mem O.toSubring 3504
  have n6224 : (6224:K)∈O := natCast_mem O.toSubring 6224
  have n6360 : (6360:K)∈O := natCast_mem O.toSubring 6360
  have n9264 : (9264:K)∈O := natCast_mem O.toSubring 9264
  have n11728 : (11728:K)∈O := natCast_mem O.toSubring 11728
  exact (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1224 (O.pow_mem mB 2)) mZ) (O.pow_mem ma 6)) (O.pow_mem mt 8)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n95 (O.pow_mem mB 2)) (O.pow_mem ma 8)) me) (O.pow_mem mt 10))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n262 (O.pow_mem mB 2)) (O.pow_mem ma 7)) me) ml) (O.pow_mem mt 8))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n740 (O.pow_mem mB 2)) (O.pow_mem ma 6)) mc) me) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n248 (O.pow_mem mB 2)) (O.pow_mem ma 6)) me) (O.pow_mem ml 2)) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n44 (O.pow_mem mB 2)) (O.pow_mem ma 6)) me) mp6) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n76 (O.pow_mem mB 2)) (O.pow_mem ma 6)) me) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n372 mB) mM) (O.pow_mem ma 6)) (O.pow_mem mt 8))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n9264 mB) mX) mZ) (O.pow_mem ma 6)) (O.pow_mem mt 8))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n970 mB) mX) (O.pow_mem ma 8)) me) (O.pow_mem mt 10))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1784 mB) mX) (O.pow_mem ma 7)) me) ml) (O.pow_mem mt 8))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n6360 mB) mX) (O.pow_mem ma 6)) mc) me) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n952 mB) mX) (O.pow_mem ma 6)) me) (O.pow_mem ml 2)) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n860 mB) mX) (O.pow_mem ma 6)) me) mp6) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n27 mB) (O.pow_mem ma 7)) (O.pow_mem me 2)) mp7) (O.pow_mem mt 8))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n54 mB) (O.pow_mem ma 6)) (O.pow_mem me 2)) ml) mp7) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1236 mE) mZ) (O.pow_mem ma 6)) (O.pow_mem mt 8))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n12 mE) (O.pow_mem ma 8)) me) (O.pow_mem mt 10))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n12 mE) (O.pow_mem ma 7)) me) ml) (O.pow_mem mt 8))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n788 mE) (O.pow_mem ma 6)) mc) me) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n12 mE) (O.pow_mem ma 6)) me) (O.pow_mem ml 2)) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n216 mE) (O.pow_mem ma 6)) me) mp6) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n276 mE) (O.pow_mem ma 6)) me) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n12 mJ) (O.pow_mem ma 6)) (O.pow_mem mt 8))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1728 mM) mX) (O.pow_mem ma 6)) (O.pow_mem mt 8))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n11728 (O.pow_mem mX 2)) mZ) (O.pow_mem ma 6)) (O.pow_mem mt 8))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n3368 (O.pow_mem mX 2)) (O.pow_mem ma 8)) me) (O.pow_mem mt 10))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n3504 (O.pow_mem mX 2)) (O.pow_mem ma 7)) me) ml) (O.pow_mem mt 8))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n6224 (O.pow_mem mX 2)) (O.pow_mem ma 6)) mc) me) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1096 (O.pow_mem mX 2)) (O.pow_mem ma 6)) me) (O.pow_mem ml 2)) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n856 (O.pow_mem mX 2)) (O.pow_mem ma 6)) me) mp6) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n558 mX) (O.pow_mem ma 7)) (O.pow_mem me 2)) mp7) (O.pow_mem mt 8))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n216 mX) (O.pow_mem ma 6)) (O.pow_mem me 2)) ml) mp7) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n12 (O.pow_mem mZ 2)) (O.pow_mem ma 6)) me) (O.pow_mem mt 10))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n21 mZ) (O.pow_mem ma 8)) (O.pow_mem me 2)) (O.pow_mem mt 12))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n66 mZ) (O.pow_mem ma 7)) (O.pow_mem me 2)) ml) (O.pow_mem mt 10))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n144 mZ) (O.pow_mem ma 6)) mc) (O.pow_mem me 2)) (O.pow_mem mt 8))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n72 mZ) (O.pow_mem ma 6)) (O.pow_mem me 2)) (O.pow_mem ml 2)) (O.pow_mem mt 8))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n54 mZ) (O.pow_mem ma 6)) (O.pow_mem me 2)) mp6) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n132 mZ) (O.pow_mem ma 6)) (O.pow_mem me 2)) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n6 (O.pow_mem ma 10)) (O.pow_mem me 3)) (O.pow_mem mt 14))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n24 (O.pow_mem ma 9)) (O.pow_mem me 3)) ml) (O.pow_mem mt 12))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n55 (O.pow_mem ma 8)) mc) (O.pow_mem me 3)) (O.pow_mem mt 10))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n36 (O.pow_mem ma 8)) (O.pow_mem me 3)) (O.pow_mem ml 2)) (O.pow_mem mt 10))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n30 (O.pow_mem ma 8)) (O.pow_mem me 3)) mp6) (O.pow_mem mt 8))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n149 (O.pow_mem ma 7)) mc) (O.pow_mem me 3)) ml) (O.pow_mem mt 8))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n24 (O.pow_mem ma 7)) (O.pow_mem me 3)) (O.pow_mem ml 3)) (O.pow_mem mt 8))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n60 (O.pow_mem ma 7)) (O.pow_mem me 3)) ml) mp6) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n212 (O.pow_mem ma 6)) (O.pow_mem mc 2)) (O.pow_mem me 3)) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n136 (O.pow_mem ma 6)) mc) (O.pow_mem me 3)) (O.pow_mem ml 2)) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n100 (O.pow_mem ma 6)) mc) (O.pow_mem me 3)) mp6) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n12 (O.pow_mem ma 6)) mc) (O.pow_mem me 3)) mp8) (O.pow_mem mt 8))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n4 (O.pow_mem ma 6)) mc) (O.pow_mem me 3)) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n6 (O.pow_mem ma 6)) (O.pow_mem me 3)) (O.pow_mem ml 4)) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n30 (O.pow_mem ma 6)) (O.pow_mem me 3)) (O.pow_mem ml 2)) mp6) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n72 (O.pow_mem ma 6)) (O.pow_mem me 3)) mp12) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n24 (O.pow_mem ma 6)) (O.pow_mem me 3)) (O.pow_mem mp6 2)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n192 (O.pow_mem ma 6)) (O.pow_mem me 3)) mp6) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n54 (O.pow_mem ma 6)) (O.pow_mem me 3)) (O.pow_mem mp7 2)) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n192 (O.pow_mem ma 6)) (O.pow_mem me 3)) mp9) (O.pow_mem mt 2)))

theorem memloTail02W0m {O : ValuationSubring K} {a t B X E F G : K}
    (ma : a∈O) (mt : t∈O) (mB : B∈O) (mX : X∈O) (mE : E∈O) (mF : F∈O) (mG : G∈O) :
    loTail02W0m a t B X E F G ∈ O := by
  have n144 : (144:K)∈O := natCast_mem O.toSubring 144
  have n576 : (576:K)∈O := natCast_mem O.toSubring 576
  have n776 : (776:K)∈O := natCast_mem O.toSubring 776
  have n984 : (984:K)∈O := natCast_mem O.toSubring 984
  have n1032 : (1032:K)∈O := natCast_mem O.toSubring 1032
  have n1616 : (1616:K)∈O := natCast_mem O.toSubring 1616
  have n6160 : (6160:K)∈O := natCast_mem O.toSubring 6160
  have n6352 : (6352:K)∈O := natCast_mem O.toSubring 6352
  have n6528 : (6528:K)∈O := natCast_mem O.toSubring 6528
  have n7688 : (7688:K)∈O := natCast_mem O.toSubring 7688
  have n16288 : (16288:K)∈O := natCast_mem O.toSubring 16288
  exact (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.neg_mem n984) (O.pow_mem mB 4)) (O.pow_mem ma 6)) (O.pow_mem mt 5)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n6160 (O.pow_mem mB 3)) mX) (O.pow_mem ma 6)) (O.pow_mem mt 5))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n776 (O.pow_mem mB 2)) mE) (O.pow_mem ma 6)) (O.pow_mem mt 5))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1032 (O.pow_mem mB 2)) (O.pow_mem mX 2)) (O.pow_mem ma 6)) (O.pow_mem mt 5))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n7688 mB) mE) mX) (O.pow_mem ma 6)) (O.pow_mem mt 5))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n576 mB) mF) (O.pow_mem ma 6)) (O.pow_mem mt 5))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n16288 mB) (O.pow_mem mX 3)) (O.pow_mem ma 6)) (O.pow_mem mt 5))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n576 (O.pow_mem mE 2)) (O.pow_mem ma 6)) (O.pow_mem mt 5))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n6352 mE) (O.pow_mem mX 2)) (O.pow_mem ma 6)) (O.pow_mem mt 5))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1616 mF) mX) (O.pow_mem ma 6)) (O.pow_mem mt 5))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n144 mG) (O.pow_mem ma 6)) (O.pow_mem mt 5))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n6528 (O.pow_mem mX 4)) (O.pow_mem ma 6)) (O.pow_mem mt 5)))

theorem low0W0m (r : Remaining) (g : ScaledW0m h O η) :
    Reduces O (η^4*gLo0W0m (realInclusion m.a) (q68 h) (realInclusion m.lam) (W h) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (realInclusion (r.m₂ 0)) (realInclusion (r.f₃ 0)) (k h)⁻¹ (X h) (δ (X h)) (δ (δ (X h))) (δ (δ (δ (X h)))) (V76 h) (δ (V76 h)) (δ (δ (V76 h)))) 0 := by
  rw [nLo0W0m]
  have re (y : ℝ) : realInclusion y∈O := g.co (y:ℂ)
  have mc : q68 h∈O := O.toSubring.mul_mem (g.co _) (g.co _)
  have low0 := smulW1f g.te (memloTail00W0m (re m.a) mc (re m.lam) (re (r.p₂ 0)) (re (r.p₂ 1)) (re (r.p₂ 2)) (re (r.m₂ 0)) (re (r.f₃ 0)) (as_member g.st) (as_member g.te) g.mB g.mX g.mE g.mZ g.mM g.mJ)
  have low2 := smulW1f g.st (memloTail02W0m (re m.a) (as_member g.st) g.mB g.mX g.mE g.mF g.mG)
  exact (saddW1f low0 low2)

noncomputable def loTail10W0m {L : Type} [Field L] (a c l p5 p6 p7 p8 p10 p13 t e B X E F Z M J : L) : L :=
  -816*B^3*a^5*p7*t^4 + 912*B^2*X*a^5*p7*t^4 - 1786*B^2*Z*a^5*l*t^6 + 1136*B^2*a^5*c*e*l*t^4 - 90*B^2*a^5*e*l^3*t^4 + 96*B^2*a^5*e*l*p6*t^2 - 156*B^2*a^5*e*l*t^2 - 28*B^2*a^5*e*p5*t^2 - 1188*B*E*a^5*p7*t^4 + 558*B*M*a^5*l*t^6 + 6828*B*X*Z*a^5*l*t^6 - 148*B*X*a^6*e*t^4 - 6200*B*X*a^5*c*e*l*t^4 + 144*B*X*a^5*e*l^3*t^4 - 576*B*X*a^5*e*l*p6*t^2 + 528*B*X*a^5*e*l*t^2 + 56*B*X*a^5*e*p5*t^2 + 1161*B*Z*a^5*e*p7*t^6 - 759*B*a^5*c*e^2*p7*t^4 + 27*B*a^5*e^2*l^2*p7*t^4 - 216*B*a^5*e^2*p10*t^2 + 72*B*a^5*e^2*p13*t^2 - 396*B*a^5*e^2*p6*p7*t^2 + 1848*E*X*a^5*p7*t^4 + 312*E*Z*a^5*l*t^6 - 480*E*a^5*c*e*l*t^4 - 12*E*a^5*e*l^3*t^4 - 96*E*a^5*e*l*p6*t^2 + 144*E*a^5*e*l*t^2 - 144*F*a^5*p7*t^4 + 36*J*a^5*l*t^6 - 1624*M*X*a^5*l*t^6 - 90*M*a^5*e*p7*t^6 - 3336*X^2*Z*a^5*l*t^6 + 1088*X^2*a^6*e*t^4 + 3852*X^2*a^5*c*e*l*t^4 - 48*X^2*a^5*e*l^3*t^4 + 336*X^2*a^5*e*l*p6*t^2 - 144*X^2*a^5*e*l*t^2 - 2400*X*Z*a^5*e*p7*t^6 + 1344*X*a^5*c*e^2*p7*t^4 - 54*X*a^5*e^2*l^2*p7*t^4 + 432*X*a^5*e^2*p10*t^2 - 144*X*a^5*e^2*p13*t^2 + 288*X*a^5*e^2*p6*p7*t^2 - 18*Z^2*a^5*e*l*t^8 + 367*Z*a^5*c*e^2*l*t^6 + 30*Z*a^5*e^2*l^3*t^6 - 72*Z*a^5*e^2*l*p6*t^4 + 192*Z*a^5*e^2*l*t^4 - 24*a^6*e^3*t^2 - 379*a^5*c^2*e^3*l*t^4 - 45*a^5*c*e^3*l^3*t^4 - 60*a^5*c*e^3*l*p6*t^2 + 24*a^5*c*e^3*l*p8*t^6 + 24*a^5*c*e^3*l*t^2 + 52*a^5*c*e^3*p5*t^2 + 36*a^5*e^3*l*p6 + 96*a^5*e^3*l - 12*a^5*e^3*p5*p6

noncomputable def loTail12W0m {L : Type} [Field L] (a l t B X E F G : L) : L :=
  1376*B^4*a^5*l*t^3 - 4032*B^3*X*a^5*l*t^3 + 2040*B^2*E*a^5*l*t^3 - 4520*B^2*X^2*a^5*l*t^3 - 8080*B*E*X*a^5*l*t^3 - 72*B*F*a^5*l*t^3 + 11776*B*X^3*a^5*l*t^3 - 240*E^2*a^5*l*t^3 + 5776*E*X^2*a^5*l*t^3 + 240*F*X*a^5*l*t^3 - 48*G*a^5*l*t^3 - 5248*X^4*a^5*l*t^3

theorem nLo1W0m {L : Type} [Field L] (a c l w p5 p6 p7 p8 p10 p13 t x d f g v p q e : L) :
    let B := e*w
    let X := e*x
    let E := e^2*d
    let F := e^3*f
    let G := e^4*g
    let Z := e*v
    let M := e^2*p
    let J := e^3*q
    e^4*gLo1W0m a c l w p5 p6 p7 p8 p10 p13 t x d f g v p q=
    e*loTail10W0m a c l p5 p6 p7 p8 p10 p13 t e B X E F Z M J +
    t*loTail12W0m a l t B X E F G := by
  intro B X E F G Z M J
  unfold gLo1W0m loTail10W0m loTail12W0m B X E F G Z M J
  ring

theorem memloTail10W0m {O : ValuationSubring K} {a c l p5 p6 p7 p8 p10 p13 t e B X E F Z M J : K}
    (ma : a∈O) (mc : c∈O) (ml : l∈O) (mp5 : p5∈O) (mp6 : p6∈O) (mp7 : p7∈O) (mp8 : p8∈O) (mp10 : p10∈O) (mp13 : p13∈O) (mt : t∈O) (me : e∈O) (mB : B∈O) (mX : X∈O) (mE : E∈O) (mF : F∈O) (mZ : Z∈O) (mM : M∈O) (mJ : J∈O) :
    loTail10W0m a c l p5 p6 p7 p8 p10 p13 t e B X E F Z M J ∈ O := by
  have n12 : (12:K)∈O := natCast_mem O.toSubring 12
  have n18 : (18:K)∈O := natCast_mem O.toSubring 18
  have n24 : (24:K)∈O := natCast_mem O.toSubring 24
  have n27 : (27:K)∈O := natCast_mem O.toSubring 27
  have n28 : (28:K)∈O := natCast_mem O.toSubring 28
  have n30 : (30:K)∈O := natCast_mem O.toSubring 30
  have n36 : (36:K)∈O := natCast_mem O.toSubring 36
  have n45 : (45:K)∈O := natCast_mem O.toSubring 45
  have n48 : (48:K)∈O := natCast_mem O.toSubring 48
  have n52 : (52:K)∈O := natCast_mem O.toSubring 52
  have n54 : (54:K)∈O := natCast_mem O.toSubring 54
  have n56 : (56:K)∈O := natCast_mem O.toSubring 56
  have n60 : (60:K)∈O := natCast_mem O.toSubring 60
  have n72 : (72:K)∈O := natCast_mem O.toSubring 72
  have n90 : (90:K)∈O := natCast_mem O.toSubring 90
  have n96 : (96:K)∈O := natCast_mem O.toSubring 96
  have n144 : (144:K)∈O := natCast_mem O.toSubring 144
  have n148 : (148:K)∈O := natCast_mem O.toSubring 148
  have n156 : (156:K)∈O := natCast_mem O.toSubring 156
  have n192 : (192:K)∈O := natCast_mem O.toSubring 192
  have n216 : (216:K)∈O := natCast_mem O.toSubring 216
  have n288 : (288:K)∈O := natCast_mem O.toSubring 288
  have n312 : (312:K)∈O := natCast_mem O.toSubring 312
  have n336 : (336:K)∈O := natCast_mem O.toSubring 336
  have n367 : (367:K)∈O := natCast_mem O.toSubring 367
  have n379 : (379:K)∈O := natCast_mem O.toSubring 379
  have n396 : (396:K)∈O := natCast_mem O.toSubring 396
  have n432 : (432:K)∈O := natCast_mem O.toSubring 432
  have n480 : (480:K)∈O := natCast_mem O.toSubring 480
  have n528 : (528:K)∈O := natCast_mem O.toSubring 528
  have n558 : (558:K)∈O := natCast_mem O.toSubring 558
  have n576 : (576:K)∈O := natCast_mem O.toSubring 576
  have n759 : (759:K)∈O := natCast_mem O.toSubring 759
  have n816 : (816:K)∈O := natCast_mem O.toSubring 816
  have n912 : (912:K)∈O := natCast_mem O.toSubring 912
  have n1088 : (1088:K)∈O := natCast_mem O.toSubring 1088
  have n1136 : (1136:K)∈O := natCast_mem O.toSubring 1136
  have n1161 : (1161:K)∈O := natCast_mem O.toSubring 1161
  have n1188 : (1188:K)∈O := natCast_mem O.toSubring 1188
  have n1344 : (1344:K)∈O := natCast_mem O.toSubring 1344
  have n1624 : (1624:K)∈O := natCast_mem O.toSubring 1624
  have n1786 : (1786:K)∈O := natCast_mem O.toSubring 1786
  have n1848 : (1848:K)∈O := natCast_mem O.toSubring 1848
  have n2400 : (2400:K)∈O := natCast_mem O.toSubring 2400
  have n3336 : (3336:K)∈O := natCast_mem O.toSubring 3336
  have n3852 : (3852:K)∈O := natCast_mem O.toSubring 3852
  have n6200 : (6200:K)∈O := natCast_mem O.toSubring 6200
  have n6828 : (6828:K)∈O := natCast_mem O.toSubring 6828
  exact (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.neg_mem n816) (O.pow_mem mB 3)) (O.pow_mem ma 5)) mp7) (O.pow_mem mt 4)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n912 (O.pow_mem mB 2)) mX) (O.pow_mem ma 5)) mp7) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1786 (O.pow_mem mB 2)) mZ) (O.pow_mem ma 5)) ml) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1136 (O.pow_mem mB 2)) (O.pow_mem ma 5)) mc) me) ml) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n90 (O.pow_mem mB 2)) (O.pow_mem ma 5)) me) (O.pow_mem ml 3)) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n96 (O.pow_mem mB 2)) (O.pow_mem ma 5)) me) ml) mp6) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n156 (O.pow_mem mB 2)) (O.pow_mem ma 5)) me) ml) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n28 (O.pow_mem mB 2)) (O.pow_mem ma 5)) me) mp5) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1188 mB) mE) (O.pow_mem ma 5)) mp7) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n558 mB) mM) (O.pow_mem ma 5)) ml) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n6828 mB) mX) mZ) (O.pow_mem ma 5)) ml) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n148 mB) mX) (O.pow_mem ma 6)) me) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n6200 mB) mX) (O.pow_mem ma 5)) mc) me) ml) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n144 mB) mX) (O.pow_mem ma 5)) me) (O.pow_mem ml 3)) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n576 mB) mX) (O.pow_mem ma 5)) me) ml) mp6) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n528 mB) mX) (O.pow_mem ma 5)) me) ml) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n56 mB) mX) (O.pow_mem ma 5)) me) mp5) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1161 mB) mZ) (O.pow_mem ma 5)) me) mp7) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n759 mB) (O.pow_mem ma 5)) mc) (O.pow_mem me 2)) mp7) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n27 mB) (O.pow_mem ma 5)) (O.pow_mem me 2)) (O.pow_mem ml 2)) mp7) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n216 mB) (O.pow_mem ma 5)) (O.pow_mem me 2)) mp10) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n72 mB) (O.pow_mem ma 5)) (O.pow_mem me 2)) mp13) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n396 mB) (O.pow_mem ma 5)) (O.pow_mem me 2)) mp6) mp7) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1848 mE) mX) (O.pow_mem ma 5)) mp7) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n312 mE) mZ) (O.pow_mem ma 5)) ml) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n480 mE) (O.pow_mem ma 5)) mc) me) ml) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n12 mE) (O.pow_mem ma 5)) me) (O.pow_mem ml 3)) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n96 mE) (O.pow_mem ma 5)) me) ml) mp6) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n144 mE) (O.pow_mem ma 5)) me) ml) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n144 mF) (O.pow_mem ma 5)) mp7) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n36 mJ) (O.pow_mem ma 5)) ml) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1624 mM) mX) (O.pow_mem ma 5)) ml) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n90 mM) (O.pow_mem ma 5)) me) mp7) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n3336 (O.pow_mem mX 2)) mZ) (O.pow_mem ma 5)) ml) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1088 (O.pow_mem mX 2)) (O.pow_mem ma 6)) me) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n3852 (O.pow_mem mX 2)) (O.pow_mem ma 5)) mc) me) ml) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n48 (O.pow_mem mX 2)) (O.pow_mem ma 5)) me) (O.pow_mem ml 3)) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n336 (O.pow_mem mX 2)) (O.pow_mem ma 5)) me) ml) mp6) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n144 (O.pow_mem mX 2)) (O.pow_mem ma 5)) me) ml) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n2400 mX) mZ) (O.pow_mem ma 5)) me) mp7) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1344 mX) (O.pow_mem ma 5)) mc) (O.pow_mem me 2)) mp7) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n54 mX) (O.pow_mem ma 5)) (O.pow_mem me 2)) (O.pow_mem ml 2)) mp7) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n432 mX) (O.pow_mem ma 5)) (O.pow_mem me 2)) mp10) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n144 mX) (O.pow_mem ma 5)) (O.pow_mem me 2)) mp13) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n288 mX) (O.pow_mem ma 5)) (O.pow_mem me 2)) mp6) mp7) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n18 (O.pow_mem mZ 2)) (O.pow_mem ma 5)) me) ml) (O.pow_mem mt 8))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n367 mZ) (O.pow_mem ma 5)) mc) (O.pow_mem me 2)) ml) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n30 mZ) (O.pow_mem ma 5)) (O.pow_mem me 2)) (O.pow_mem ml 3)) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n72 mZ) (O.pow_mem ma 5)) (O.pow_mem me 2)) ml) mp6) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n192 mZ) (O.pow_mem ma 5)) (O.pow_mem me 2)) ml) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n24 (O.pow_mem ma 6)) (O.pow_mem me 3)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n379 (O.pow_mem ma 5)) (O.pow_mem mc 2)) (O.pow_mem me 3)) ml) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n45 (O.pow_mem ma 5)) mc) (O.pow_mem me 3)) (O.pow_mem ml 3)) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n60 (O.pow_mem ma 5)) mc) (O.pow_mem me 3)) ml) mp6) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n24 (O.pow_mem ma 5)) mc) (O.pow_mem me 3)) ml) mp8) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n24 (O.pow_mem ma 5)) mc) (O.pow_mem me 3)) ml) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n52 (O.pow_mem ma 5)) mc) (O.pow_mem me 3)) mp5) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n36 (O.pow_mem ma 5)) (O.pow_mem me 3)) ml) mp6)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n96 (O.pow_mem ma 5)) (O.pow_mem me 3)) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n12 (O.pow_mem ma 5)) (O.pow_mem me 3)) mp5) mp6))

theorem memloTail12W0m {O : ValuationSubring K} {a l t B X E F G : K}
    (ma : a∈O) (ml : l∈O) (mt : t∈O) (mB : B∈O) (mX : X∈O) (mE : E∈O) (mF : F∈O) (mG : G∈O) :
    loTail12W0m a l t B X E F G ∈ O := by
  have n48 : (48:K)∈O := natCast_mem O.toSubring 48
  have n72 : (72:K)∈O := natCast_mem O.toSubring 72
  have n240 : (240:K)∈O := natCast_mem O.toSubring 240
  have n1376 : (1376:K)∈O := natCast_mem O.toSubring 1376
  have n2040 : (2040:K)∈O := natCast_mem O.toSubring 2040
  have n4032 : (4032:K)∈O := natCast_mem O.toSubring 4032
  have n4520 : (4520:K)∈O := natCast_mem O.toSubring 4520
  have n5248 : (5248:K)∈O := natCast_mem O.toSubring 5248
  have n5776 : (5776:K)∈O := natCast_mem O.toSubring 5776
  have n8080 : (8080:K)∈O := natCast_mem O.toSubring 8080
  have n11776 : (11776:K)∈O := natCast_mem O.toSubring 11776
  exact (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1376 (O.pow_mem mB 4)) (O.pow_mem ma 5)) ml) (O.pow_mem mt 3)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n4032 (O.pow_mem mB 3)) mX) (O.pow_mem ma 5)) ml) (O.pow_mem mt 3))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n2040 (O.pow_mem mB 2)) mE) (O.pow_mem ma 5)) ml) (O.pow_mem mt 3))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n4520 (O.pow_mem mB 2)) (O.pow_mem mX 2)) (O.pow_mem ma 5)) ml) (O.pow_mem mt 3))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n8080 mB) mE) mX) (O.pow_mem ma 5)) ml) (O.pow_mem mt 3))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n72 mB) mF) (O.pow_mem ma 5)) ml) (O.pow_mem mt 3))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n11776 mB) (O.pow_mem mX 3)) (O.pow_mem ma 5)) ml) (O.pow_mem mt 3))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n240 (O.pow_mem mE 2)) (O.pow_mem ma 5)) ml) (O.pow_mem mt 3))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n5776 mE) (O.pow_mem mX 2)) (O.pow_mem ma 5)) ml) (O.pow_mem mt 3))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n240 mF) mX) (O.pow_mem ma 5)) ml) (O.pow_mem mt 3))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n48 mG) (O.pow_mem ma 5)) ml) (O.pow_mem mt 3))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n5248 (O.pow_mem mX 4)) (O.pow_mem ma 5)) ml) (O.pow_mem mt 3)))

theorem low1W0m (r : Remaining) (g : ScaledW0m h O η) :
    Reduces O (η^4*gLo1W0m (realInclusion m.a) (q68 h) (realInclusion m.lam) (W h) (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (realInclusion (r.m₂ 1)) (realInclusion (r.f₃ 1)) (k h)⁻¹ (X h) (δ (X h)) (δ (δ (X h))) (δ (δ (δ (X h)))) (V76 h) (δ (V76 h)) (δ (δ (V76 h)))) 0 := by
  rw [nLo1W0m]
  have re (y : ℝ) : realInclusion y∈O := g.co (y:ℂ)
  have mc : q68 h∈O := O.toSubring.mul_mem (g.co _) (g.co _)
  have low0 := smulW1f g.te (memloTail10W0m (re m.a) mc (re m.lam) (re r.K₀) (re (r.p₂ 0)) (re (r.p₂ 1)) (re (r.p₂ 2)) (re (r.m₂ 1)) (re (r.f₃ 1)) (as_member g.st) (as_member g.te) g.mB g.mX g.mE g.mF g.mZ g.mM g.mJ)
  have low2 := smulW1f g.st (memloTail12W0m (re m.a) (re m.lam) (as_member g.st) g.mB g.mX g.mE g.mF g.mG)
  exact (saddW1f low0 low2)

noncomputable def loTail20W0m {L : Type} [Field L] (a c l p5 p6 p7 p8 p9 p11 p12 p14 p16 t e I B X E Z M J : L) : L :=
  14648*B^2*Z*a^4*c*t^4 - 6240*B^2*a^4*c^2*e*t^2 - 294*B^2*a^4*c*e*l^2*t^2 - 624*B^2*a^4*c*e*p6 - 4*B^2*a^4*c*e*p8*t^4 + 2520*B^2*a^4*c*e - 2392*B*M*a^4*c*t^4 + 996*B*X^2*a^5*p7*t^4 + 20416*B*X*Z*a^4*c*t^4 - 96*B*X*a^4*c^2*e*t^2 + 1308*B*X*a^4*c*e*l^2*t^2 - 976*B*X*a^4*c*e*p6 - 532*B*X*a^4*c*e*p8*t^4 - 64*B*X*a^4*c*e + 288*B*a^5*e^2*p7*t^2 + 27*B*a^4*c*e^2*l*p7*t^2 + 12536*E*Z*a^4*c*t^4 - 4000*E*a^4*c^2*e*t^2 + 180*E*a^4*c*e*l^2*t^2 - 936*E*a^4*c*e*p6 - 120*E*a^4*c*e*p8*t^4 + 1288*E*a^4*c*e + 72*I^2*a^4*c*e*p12 - 96*I^2*a^4*c*e*p6^2 + 72*I^2*a^4*c*e*p6 - 288*I^2*a^4*c*e*p9 - 120*I^2*a^4*c*e + 512*J*a^4*c*t^4 + 448*M*X*a^4*c*t^4 - 1032*X^3*a^5*p7*t^4 - 18288*X^2*Z*a^4*c*t^4 + 784*X^2*a^4*c^2*e*t^2 - 680*X^2*a^4*c*e*l^2*t^2 + 992*X^2*a^4*c*e*p6 + 608*X^2*a^4*c*e*p8*t^4 - 1648*X^2*a^4*c*e - 108*X*a^5*e^2*p7*t^2 - 8694*Z^2*a^4*c*e*t^6 + 6424*Z*a^4*c^2*e^2*t^4 - 244*Z*a^4*c*e^2*l^2*t^4 + 1960*Z*a^4*c*e^2*p6*t^2 - 36*Z*a^4*c*e^2*p8*t^6 - 2248*Z*a^4*c*e^2*t^2 - 1328*a^4*c^3*e^3*t^2 + 191*a^4*c^2*e^3*l^2*t^2 - 592*a^4*c^2*e^3*p6 - 26*a^4*c^2*e^3*p8*t^4 + 776*a^4*c^2*e^3 + 3*a^4*c*e^3*l^4*t^2 + 12*a^4*c*e^3*l^2*p6 - 12*a^4*c*e^3*l^2*p8*t^4 - 54*a^4*c*e^3*l^2 - 18*a^4*c*e^3*l*p5 - 144*a^4*c*e^3*p11*t^2 + 24*a^4*c*e^3*p14*t^2 + 24*a^4*c*e^3*p16 - 72*a^4*c*e^3*p6*p8*t^2 - 30*a^4*c*e^3*p7^2*t^2 - 48*a^4*c*e^3*p8*t^2

noncomputable def loTail22W0m {L : Type} [Field L] (a c l t B X E F G : L) : L :=
  -4528*B^4*a^4*c*t - 14880*B^3*X*a^4*c*t - 9712*B^2*E*a^4*c*t + 21584*B^2*X^2*a^4*c*t + 1312*B*E*X*a^4*c*t + 1280*B*F*a^4*c*t - 14176*B*X^3*a^4*c*t - 3632*E^2*a^4*c*t + 48*E^2*a^4*l^2*t - 1968*E*X^2*a^4*c*t - 512*F*X*a^4*c*t + 192*G*a^4*c*t + 4880*X^4*a^4*c*t

theorem nLo2W0m {L : Type} [Field L] (a c l w p5 p6 p7 p8 p9 p11 p12 p14 p16 k t x d f g v p q e : L) :
    let I := e*k
    let B := e*w
    let X := e*x
    let E := e^2*d
    let F := e^3*f
    let G := e^4*g
    let Z := e*v
    let M := e^2*p
    let J := e^3*q
    e^4*gLo2W0m a c l w p5 p6 p7 p8 p9 p11 p12 p14 p16 k t x d f g v p q=
    e*loTail20W0m a c l p5 p6 p7 p8 p9 p11 p12 p14 p16 t e I B X E Z M J +
    t*loTail22W0m a c l t B X E F G := by
  intro I B X E F G Z M J
  unfold gLo2W0m loTail20W0m loTail22W0m I B X E F G Z M J
  ring

theorem memloTail20W0m {O : ValuationSubring K} {a c l p5 p6 p7 p8 p9 p11 p12 p14 p16 t e I B X E Z M J : K}
    (ma : a∈O) (mc : c∈O) (ml : l∈O) (mp5 : p5∈O) (mp6 : p6∈O) (mp7 : p7∈O) (mp8 : p8∈O) (mp9 : p9∈O) (mp11 : p11∈O) (mp12 : p12∈O) (mp14 : p14∈O) (mp16 : p16∈O) (mt : t∈O) (me : e∈O) (mI : I∈O) (mB : B∈O) (mX : X∈O) (mE : E∈O) (mZ : Z∈O) (mM : M∈O) (mJ : J∈O) :
    loTail20W0m a c l p5 p6 p7 p8 p9 p11 p12 p14 p16 t e I B X E Z M J ∈ O := by
  have n3 : (3:K)∈O := natCast_mem O.toSubring 3
  have n4 : (4:K)∈O := natCast_mem O.toSubring 4
  have n12 : (12:K)∈O := natCast_mem O.toSubring 12
  have n18 : (18:K)∈O := natCast_mem O.toSubring 18
  have n24 : (24:K)∈O := natCast_mem O.toSubring 24
  have n26 : (26:K)∈O := natCast_mem O.toSubring 26
  have n27 : (27:K)∈O := natCast_mem O.toSubring 27
  have n30 : (30:K)∈O := natCast_mem O.toSubring 30
  have n36 : (36:K)∈O := natCast_mem O.toSubring 36
  have n48 : (48:K)∈O := natCast_mem O.toSubring 48
  have n54 : (54:K)∈O := natCast_mem O.toSubring 54
  have n64 : (64:K)∈O := natCast_mem O.toSubring 64
  have n72 : (72:K)∈O := natCast_mem O.toSubring 72
  have n96 : (96:K)∈O := natCast_mem O.toSubring 96
  have n108 : (108:K)∈O := natCast_mem O.toSubring 108
  have n120 : (120:K)∈O := natCast_mem O.toSubring 120
  have n144 : (144:K)∈O := natCast_mem O.toSubring 144
  have n180 : (180:K)∈O := natCast_mem O.toSubring 180
  have n191 : (191:K)∈O := natCast_mem O.toSubring 191
  have n244 : (244:K)∈O := natCast_mem O.toSubring 244
  have n288 : (288:K)∈O := natCast_mem O.toSubring 288
  have n294 : (294:K)∈O := natCast_mem O.toSubring 294
  have n448 : (448:K)∈O := natCast_mem O.toSubring 448
  have n512 : (512:K)∈O := natCast_mem O.toSubring 512
  have n532 : (532:K)∈O := natCast_mem O.toSubring 532
  have n592 : (592:K)∈O := natCast_mem O.toSubring 592
  have n608 : (608:K)∈O := natCast_mem O.toSubring 608
  have n624 : (624:K)∈O := natCast_mem O.toSubring 624
  have n680 : (680:K)∈O := natCast_mem O.toSubring 680
  have n776 : (776:K)∈O := natCast_mem O.toSubring 776
  have n784 : (784:K)∈O := natCast_mem O.toSubring 784
  have n936 : (936:K)∈O := natCast_mem O.toSubring 936
  have n976 : (976:K)∈O := natCast_mem O.toSubring 976
  have n992 : (992:K)∈O := natCast_mem O.toSubring 992
  have n996 : (996:K)∈O := natCast_mem O.toSubring 996
  have n1032 : (1032:K)∈O := natCast_mem O.toSubring 1032
  have n1288 : (1288:K)∈O := natCast_mem O.toSubring 1288
  have n1308 : (1308:K)∈O := natCast_mem O.toSubring 1308
  have n1328 : (1328:K)∈O := natCast_mem O.toSubring 1328
  have n1648 : (1648:K)∈O := natCast_mem O.toSubring 1648
  have n1960 : (1960:K)∈O := natCast_mem O.toSubring 1960
  have n2248 : (2248:K)∈O := natCast_mem O.toSubring 2248
  have n2392 : (2392:K)∈O := natCast_mem O.toSubring 2392
  have n2520 : (2520:K)∈O := natCast_mem O.toSubring 2520
  have n4000 : (4000:K)∈O := natCast_mem O.toSubring 4000
  have n6240 : (6240:K)∈O := natCast_mem O.toSubring 6240
  have n6424 : (6424:K)∈O := natCast_mem O.toSubring 6424
  have n8694 : (8694:K)∈O := natCast_mem O.toSubring 8694
  have n12536 : (12536:K)∈O := natCast_mem O.toSubring 12536
  have n14648 : (14648:K)∈O := natCast_mem O.toSubring 14648
  have n18288 : (18288:K)∈O := natCast_mem O.toSubring 18288
  have n20416 : (20416:K)∈O := natCast_mem O.toSubring 20416
  exact (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n14648 (O.pow_mem mB 2)) mZ) (O.pow_mem ma 4)) mc) (O.pow_mem mt 4)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n6240 (O.pow_mem mB 2)) (O.pow_mem ma 4)) (O.pow_mem mc 2)) me) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n294 (O.pow_mem mB 2)) (O.pow_mem ma 4)) mc) me) (O.pow_mem ml 2)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n624 (O.pow_mem mB 2)) (O.pow_mem ma 4)) mc) me) mp6)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n4 (O.pow_mem mB 2)) (O.pow_mem ma 4)) mc) me) mp8) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n2520 (O.pow_mem mB 2)) (O.pow_mem ma 4)) mc) me)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n2392 mB) mM) (O.pow_mem ma 4)) mc) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n996 mB) (O.pow_mem mX 2)) (O.pow_mem ma 5)) mp7) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n20416 mB) mX) mZ) (O.pow_mem ma 4)) mc) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n96 mB) mX) (O.pow_mem ma 4)) (O.pow_mem mc 2)) me) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1308 mB) mX) (O.pow_mem ma 4)) mc) me) (O.pow_mem ml 2)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n976 mB) mX) (O.pow_mem ma 4)) mc) me) mp6)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n532 mB) mX) (O.pow_mem ma 4)) mc) me) mp8) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n64 mB) mX) (O.pow_mem ma 4)) mc) me)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n288 mB) (O.pow_mem ma 5)) (O.pow_mem me 2)) mp7) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n27 mB) (O.pow_mem ma 4)) mc) (O.pow_mem me 2)) ml) mp7) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n12536 mE) mZ) (O.pow_mem ma 4)) mc) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n4000 mE) (O.pow_mem ma 4)) (O.pow_mem mc 2)) me) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n180 mE) (O.pow_mem ma 4)) mc) me) (O.pow_mem ml 2)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n936 mE) (O.pow_mem ma 4)) mc) me) mp6)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n120 mE) (O.pow_mem ma 4)) mc) me) mp8) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1288 mE) (O.pow_mem ma 4)) mc) me)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n72 (O.pow_mem mI 2)) (O.pow_mem ma 4)) mc) me) mp12)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n96 (O.pow_mem mI 2)) (O.pow_mem ma 4)) mc) me) (O.pow_mem mp6 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n72 (O.pow_mem mI 2)) (O.pow_mem ma 4)) mc) me) mp6)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n288 (O.pow_mem mI 2)) (O.pow_mem ma 4)) mc) me) mp9)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n120 (O.pow_mem mI 2)) (O.pow_mem ma 4)) mc) me)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n512 mJ) (O.pow_mem ma 4)) mc) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n448 mM) mX) (O.pow_mem ma 4)) mc) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1032 (O.pow_mem mX 3)) (O.pow_mem ma 5)) mp7) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n18288 (O.pow_mem mX 2)) mZ) (O.pow_mem ma 4)) mc) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n784 (O.pow_mem mX 2)) (O.pow_mem ma 4)) (O.pow_mem mc 2)) me) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n680 (O.pow_mem mX 2)) (O.pow_mem ma 4)) mc) me) (O.pow_mem ml 2)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n992 (O.pow_mem mX 2)) (O.pow_mem ma 4)) mc) me) mp6)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n608 (O.pow_mem mX 2)) (O.pow_mem ma 4)) mc) me) mp8) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1648 (O.pow_mem mX 2)) (O.pow_mem ma 4)) mc) me)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n108 mX) (O.pow_mem ma 5)) (O.pow_mem me 2)) mp7) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n8694 (O.pow_mem mZ 2)) (O.pow_mem ma 4)) mc) me) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n6424 mZ) (O.pow_mem ma 4)) (O.pow_mem mc 2)) (O.pow_mem me 2)) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n244 mZ) (O.pow_mem ma 4)) mc) (O.pow_mem me 2)) (O.pow_mem ml 2)) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1960 mZ) (O.pow_mem ma 4)) mc) (O.pow_mem me 2)) mp6) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n36 mZ) (O.pow_mem ma 4)) mc) (O.pow_mem me 2)) mp8) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n2248 mZ) (O.pow_mem ma 4)) mc) (O.pow_mem me 2)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1328 (O.pow_mem ma 4)) (O.pow_mem mc 3)) (O.pow_mem me 3)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n191 (O.pow_mem ma 4)) (O.pow_mem mc 2)) (O.pow_mem me 3)) (O.pow_mem ml 2)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n592 (O.pow_mem ma 4)) (O.pow_mem mc 2)) (O.pow_mem me 3)) mp6)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n26 (O.pow_mem ma 4)) (O.pow_mem mc 2)) (O.pow_mem me 3)) mp8) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n776 (O.pow_mem ma 4)) (O.pow_mem mc 2)) (O.pow_mem me 3))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n3 (O.pow_mem ma 4)) mc) (O.pow_mem me 3)) (O.pow_mem ml 4)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n12 (O.pow_mem ma 4)) mc) (O.pow_mem me 3)) (O.pow_mem ml 2)) mp6)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n12 (O.pow_mem ma 4)) mc) (O.pow_mem me 3)) (O.pow_mem ml 2)) mp8) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n54 (O.pow_mem ma 4)) mc) (O.pow_mem me 3)) (O.pow_mem ml 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n18 (O.pow_mem ma 4)) mc) (O.pow_mem me 3)) ml) mp5)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n144 (O.pow_mem ma 4)) mc) (O.pow_mem me 3)) mp11) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n24 (O.pow_mem ma 4)) mc) (O.pow_mem me 3)) mp14) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n24 (O.pow_mem ma 4)) mc) (O.pow_mem me 3)) mp16)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n72 (O.pow_mem ma 4)) mc) (O.pow_mem me 3)) mp6) mp8) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n30 (O.pow_mem ma 4)) mc) (O.pow_mem me 3)) (O.pow_mem mp7 2)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n48 (O.pow_mem ma 4)) mc) (O.pow_mem me 3)) mp8) (O.pow_mem mt 2)))

theorem memloTail22W0m {O : ValuationSubring K} {a c l t B X E F G : K}
    (ma : a∈O) (mc : c∈O) (ml : l∈O) (mt : t∈O) (mB : B∈O) (mX : X∈O) (mE : E∈O) (mF : F∈O) (mG : G∈O) :
    loTail22W0m a c l t B X E F G ∈ O := by
  have n48 : (48:K)∈O := natCast_mem O.toSubring 48
  have n192 : (192:K)∈O := natCast_mem O.toSubring 192
  have n512 : (512:K)∈O := natCast_mem O.toSubring 512
  have n1280 : (1280:K)∈O := natCast_mem O.toSubring 1280
  have n1312 : (1312:K)∈O := natCast_mem O.toSubring 1312
  have n1968 : (1968:K)∈O := natCast_mem O.toSubring 1968
  have n3632 : (3632:K)∈O := natCast_mem O.toSubring 3632
  have n4528 : (4528:K)∈O := natCast_mem O.toSubring 4528
  have n4880 : (4880:K)∈O := natCast_mem O.toSubring 4880
  have n9712 : (9712:K)∈O := natCast_mem O.toSubring 9712
  have n14176 : (14176:K)∈O := natCast_mem O.toSubring 14176
  have n14880 : (14880:K)∈O := natCast_mem O.toSubring 14880
  have n21584 : (21584:K)∈O := natCast_mem O.toSubring 21584
  exact (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.neg_mem n4528) (O.pow_mem mB 4)) (O.pow_mem ma 4)) mc) mt) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n14880 (O.pow_mem mB 3)) mX) (O.pow_mem ma 4)) mc) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n9712 (O.pow_mem mB 2)) mE) (O.pow_mem ma 4)) mc) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n21584 (O.pow_mem mB 2)) (O.pow_mem mX 2)) (O.pow_mem ma 4)) mc) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1312 mB) mE) mX) (O.pow_mem ma 4)) mc) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1280 mB) mF) (O.pow_mem ma 4)) mc) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n14176 mB) (O.pow_mem mX 3)) (O.pow_mem ma 4)) mc) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n3632 (O.pow_mem mE 2)) (O.pow_mem ma 4)) mc) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n48 (O.pow_mem mE 2)) (O.pow_mem ma 4)) (O.pow_mem ml 2)) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n1968 mE) (O.pow_mem mX 2)) (O.pow_mem ma 4)) mc) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n512 mF) mX) (O.pow_mem ma 4)) mc) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n192 mG) (O.pow_mem ma 4)) mc) mt)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n4880 (O.pow_mem mX 4)) (O.pow_mem ma 4)) mc) mt))

theorem low2W0m (r : Remaining) (g : ScaledW0m h O η) :
    Reduces O (η^4*gLo2W0m (realInclusion m.a) (q68 h) (realInclusion m.lam) (W h) (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (realInclusion (r.m₂ 0)) (realInclusion (r.m₂ 2)) (realInclusion (r.f₃ 0)) (realInclusion (r.f₃ 2)) (realInclusion r.n₂) (k h) (k h)⁻¹ (X h) (δ (X h)) (δ (δ (X h))) (δ (δ (δ (X h)))) (V76 h) (δ (V76 h)) (δ (δ (V76 h)))) 0 := by
  rw [nLo2W0m]
  have re (y : ℝ) : realInclusion y∈O := g.co (y:ℂ)
  have mc : q68 h∈O := O.toSubring.mul_mem (g.co _) (g.co _)
  have low0 := smulW1f g.te (memloTail20W0m (re m.a) mc (re m.lam) (re r.K₀) (re (r.p₂ 0)) (re (r.p₂ 1)) (re (r.p₂ 2)) (re (r.m₂ 0)) (re (r.m₂ 2)) (re (r.f₃ 0)) (re (r.f₃ 2)) (re r.n₂) (as_member g.st) (as_member g.te) (as_member g.sk) g.mB g.mX g.mE g.mZ g.mM g.mJ)
  have low2 := smulW1f g.st (memloTail22W0m (re m.a) mc (re m.lam) (as_member g.st) g.mB g.mX g.mE g.mF g.mG)
  exact (saddW1f low0 low2)


end QSR.Integration.Ord.AxisField.Lower
