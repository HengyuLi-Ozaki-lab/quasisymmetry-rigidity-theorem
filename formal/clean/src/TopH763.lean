import Codes63
import Rate57
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000

noncomputable def rawH7 {F : Type} [Field F] (q k1 k2 k3 k4 k5 k6 j2 j3 j4 j5 j6 : F) : F :=
  (((((-(1008*q^4*k1^6*j2))+
    (3648*q^5*k1^4*k2*j2+
    (-(3576*q^6*k1^2*k2^2*j2))))+
    ((624*q^7*k2^3*j2+
    (-(1296*q^6*k1^3*k3*j2)))+
    (1872*q^7*k1*k2*k3*j2+
    64*q^8*k3^2*j2)))+
    (((312*q^7*k1^2*k4*j2+
    72*q^8*k2*k4*j2)+
    ((-(8*q^9*k6*j2))+
    (-(564*q^12*k1^2*j2^3))))+
    (((-(132*q^13*k2*j2^3))+
    384*q^5*k1^5*j3)+
    ((-(1152*q^6*k1^3*k2*j3))+
    768*q^7*k1*k2^2*j3))))+
    ((((384*q^7*k1^2*k3*j3+
    332*q^8*k2*k3*j3)+
    (94*q^8*k1*k4*j3+
    (-(10*q^9*k5*j3))))+
    (((-(396*q^13*k1*j2^2*j3))+
    (-(36*q^14*j2*j3^2)))+
    ((-(88*q^6*k1^4*j4))+
    200*q^7*k1^2*k2*j4)))+
    (((184*q^8*k2^2*j4+
    184*q^8*k1*k3*j4)+
    ((-(26*q^14*j2^2*j4))+
    12*q^7*k1^3*j5))+
    ((138*q^8*k1*k2*j5+
    10*q^9*k3*j5)+
    (20*q^8*k1^2*j6+
    8*q^9*k2*j6)))))

noncomputable def normH7 {F : Type} [Field F] (q k1 k2 k3 k4 k5 k6 j2 j3 j4 j5 j6 z : F) : F :=
  (((((-(1008*q^4*k1^6*j2*z^5))+
    (3648*q^5*k1^4*k2*j2*z^4+
    (-(3576*q^6*k1^2*k2^2*j2*z^3))))+
    ((624*q^7*k2^3*j2*z^2+
    (-(1296*q^6*k1^3*k3*j2*z^3)))+
    (1872*q^7*k1*k2*k3*j2*z^2+
    64*q^8*k3^2*j2*z)))+
    (((312*q^7*k1^2*k4*j2*z^2+
    72*q^8*k2*k4*j2*z)+
    ((-(8*q^9*k6*j2))+
    (-(564*q^12*k1^2*j2^3*z^3))))+
    (((-(132*q^13*k2*j2^3*z^2))+
    384*q^5*k1^5*j3*z^4)+
    ((-(1152*q^6*k1^3*k2*j3*z^3))+
    768*q^7*k1*k2^2*j3*z^2))))+
    ((((384*q^7*k1^2*k3*j3*z^2+
    332*q^8*k2*k3*j3*z)+
    (94*q^8*k1*k4*j3*z+
    (-(10*q^9*k5*j3))))+
    (((-(396*q^13*k1*j2^2*j3*z^2))+
    (-(36*q^14*j2*j3^2*z)))+
    ((-(88*q^6*k1^4*j4*z^3))+
    200*q^7*k1^2*k2*j4*z^2)))+
    (((184*q^8*k2^2*j4*z+
    184*q^8*k1*k3*j4*z)+
    ((-(26*q^14*j2^2*j4*z))+
    12*q^7*k1^3*j5*z^2))+
    ((138*q^8*k1*k2*j5*z+
    10*q^9*k3*j5)+
    (20*q^8*k1^2*j6*z+
    8*q^9*k2*j6)))))

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

theorem read_H7 : read55 h r formH7 =
    rawH7 (k h) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[3] (k h)) (δ^[4] (k h)) (δ^[5] (k h)) (δ^[6] (k h)) (δ^[2] (j h)) (δ^[3] (j h)) (δ^[4] (j h)) (δ^[5] (j h)) (δ^[6] (j h)) := rfl

theorem scale_H7 {F : Type} [Field F] (q k1 k2 k3 k4 k5 k6 j2 j3 j4 j5 j6 z ε : F) :
    ε^8*z^6*rawH7 q k1 k2 k3 k4 k5 k6 j2 j3 j4 j5 j6 =
    normH7 q (ε*k1) (ε^2*z*k2) (ε^3*z^2*k3) (ε^4*z^3*k4) (ε^5*z^4*k5) (ε^6*z^5*k6) (ε^2*z*j2) (ε^3*z^2*j3) (ε^4*z^3*j4) (ε^5*z^4*j5) (ε^6*z^5*j6) z := by
  unfold rawH7 normH7
  ring

theorem transfer_H7 {F : Type} [Field F] {O : ValuationSubring F} {q k1 k2 k3 k4 k5 k6 j2 j3 j4 j5 j6 z : F}
    {rq rk1 rk2 rk3 rk4 rk5 rk6 rj2 rj3 rj4 rj5 rj6 rz : ResidueField O}
    (hq : Reduces O q rq)
    (hk1 : Reduces O k1 rk1)
    (hk2 : Reduces O k2 rk2)
    (hk3 : Reduces O k3 rk3)
    (hk4 : Reduces O k4 rk4)
    (hk5 : Reduces O k5 rk5)
    (hk6 : Reduces O k6 rk6)
    (hj2 : Reduces O j2 rj2)
    (hj3 : Reduces O j3 rj3)
    (hj4 : Reduces O j4 rj4)
    (hj5 : Reduces O j5 rj5)
    (hj6 : Reduces O j6 rj6)
    (hz : Reduces O z rz) :
    Reduces O (normH7 q k1 k2 k3 k4 k5 k6 j2 j3 j4 j5 j6 z)
      (normH7 rq rk1 rk2 rk3 rk4 rk5 rk6 rj2 rj3 rj4 rj5 rj6 rz) := by
  exact ((((((((((num57 O 1008).mul (hq.pow 4)).mul (hk1.pow 6)).mul hj2).mul (hz.pow 5)).neg).add
    (((((((num57 O 3648).mul (hq.pow 5)).mul (hk1.pow 4)).mul hk2).mul hj2).mul (hz.pow 4)).add
    (((((((num57 O 3576).mul (hq.pow 6)).mul (hk1.pow 2)).mul (hk2.pow 2)).mul hj2).mul (hz.pow 3)).neg))).add
    (((((((num57 O 624).mul (hq.pow 7)).mul (hk2.pow 3)).mul hj2).mul (hz.pow 2)).add
    (((((((num57 O 1296).mul (hq.pow 6)).mul (hk1.pow 3)).mul hk3).mul hj2).mul (hz.pow 3)).neg)).add
    ((((((((num57 O 1872).mul (hq.pow 7)).mul hk1).mul hk2).mul hk3).mul hj2).mul (hz.pow 2)).add
    (((((num57 O 64).mul (hq.pow 8)).mul (hk3.pow 2)).mul hj2).mul hz)))).add
    (((((((((num57 O 312).mul (hq.pow 7)).mul (hk1.pow 2)).mul hk4).mul hj2).mul (hz.pow 2)).add
    ((((((num57 O 72).mul (hq.pow 8)).mul hk2).mul hk4).mul hj2).mul hz)).add
    ((((((num57 O 8).mul (hq.pow 9)).mul hk6).mul hj2).neg).add
    ((((((num57 O 564).mul (hq.pow 12)).mul (hk1.pow 2)).mul (hj2.pow 3)).mul (hz.pow 3)).neg))).add
    ((((((((num57 O 132).mul (hq.pow 13)).mul hk2).mul (hj2.pow 3)).mul (hz.pow 2)).neg).add
    (((((num57 O 384).mul (hq.pow 5)).mul (hk1.pow 5)).mul hj3).mul (hz.pow 4))).add
    ((((((((num57 O 1152).mul (hq.pow 6)).mul (hk1.pow 3)).mul hk2).mul hj3).mul (hz.pow 3)).neg).add
    ((((((num57 O 768).mul (hq.pow 7)).mul hk1).mul (hk2.pow 2)).mul hj3).mul (hz.pow 2)))))).add
    ((((((((((num57 O 384).mul (hq.pow 7)).mul (hk1.pow 2)).mul hk3).mul hj3).mul (hz.pow 2)).add
    ((((((num57 O 332).mul (hq.pow 8)).mul hk2).mul hk3).mul hj3).mul hz)).add
    (((((((num57 O 94).mul (hq.pow 8)).mul hk1).mul hk4).mul hj3).mul hz).add
    (((((num57 O 10).mul (hq.pow 9)).mul hk5).mul hj3).neg))).add
    (((((((((num57 O 396).mul (hq.pow 13)).mul hk1).mul (hj2.pow 2)).mul hj3).mul (hz.pow 2)).neg).add
    ((((((num57 O 36).mul (hq.pow 14)).mul hj2).mul (hj3.pow 2)).mul hz).neg)).add
    (((((((num57 O 88).mul (hq.pow 6)).mul (hk1.pow 4)).mul hj4).mul (hz.pow 3)).neg).add
    ((((((num57 O 200).mul (hq.pow 7)).mul (hk1.pow 2)).mul hk2).mul hj4).mul (hz.pow 2))))).add
    ((((((((num57 O 184).mul (hq.pow 8)).mul (hk2.pow 2)).mul hj4).mul hz).add
    ((((((num57 O 184).mul (hq.pow 8)).mul hk1).mul hk3).mul hj4).mul hz)).add
    (((((((num57 O 26).mul (hq.pow 14)).mul (hj2.pow 2)).mul hj4).mul hz).neg).add
    (((((num57 O 12).mul (hq.pow 7)).mul (hk1.pow 3)).mul hj5).mul (hz.pow 2)))).add
    ((((((((num57 O 138).mul (hq.pow 8)).mul hk1).mul hk2).mul hj5).mul hz).add
    ((((num57 O 10).mul (hq.pow 9)).mul hk3).mul hj5)).add
    ((((((num57 O 20).mul (hq.pow 8)).mul (hk1.pow 2)).mul hj6).mul hz).add
    ((((num57 O 8).mul (hq.pow 9)).mul hk2).mul hj6))))))

end QSR.Integration.Ord.AxisField.Fast
