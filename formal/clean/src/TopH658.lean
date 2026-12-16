import Codes58
import Rate57
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000

noncomputable def rawH6 {F : Type} [Field F] (q k1 k2 k3 k4 k5 j2 j3 j4 j5 : F) : F :=
  ((((232*q^4*k1^5*j2+
    (-(684*q^5*k1^3*k2*j2)))+
    (440*q^6*k1*k2^2*j2+
    220*q^6*k1^2*k3*j2))+
    ((72*q^7*k2*k3*j2+
    14*q^7*k1*k4*j2)+
    ((-(6*q^8*k5*j2))+
    ((-(48*q^12*k1*j2^3))+
    (-(76*q^5*k1^4*j3))))))+
    (((164*q^6*k1^2*k2*j3+
    88*q^7*k2^2*j3)+
    (84*q^7*k1*k3*j3+
    ((-(4*q^8*k4*j3))+
    (-(14*q^13*j2^2*j3)))))+
    ((12*q^6*k1^3*j4+
    96*q^7*k1*k2*j4)+
    (4*q^8*k3*j4+
    (18*q^7*k1^2*j5+
    6*q^8*k2*j5)))))

noncomputable def normH6 {F : Type} [Field F] (q k1 k2 k3 k4 k5 j2 j3 j4 j5 z : F) : F :=
  ((((232*q^4*k1^5*j2*z^4+
    (-(684*q^5*k1^3*k2*j2*z^3)))+
    (440*q^6*k1*k2^2*j2*z^2+
    220*q^6*k1^2*k3*j2*z^2))+
    ((72*q^7*k2*k3*j2*z+
    14*q^7*k1*k4*j2*z)+
    ((-(6*q^8*k5*j2))+
    ((-(48*q^12*k1*j2^3*z^2))+
    (-(76*q^5*k1^4*j3*z^3))))))+
    (((164*q^6*k1^2*k2*j3*z^2+
    88*q^7*k2^2*j3*z)+
    (84*q^7*k1*k3*j3*z+
    ((-(4*q^8*k4*j3))+
    (-(14*q^13*j2^2*j3*z)))))+
    ((12*q^6*k1^3*j4*z^2+
    96*q^7*k1*k2*j4*z)+
    (4*q^8*k3*j4+
    (18*q^7*k1^2*j5*z+
    6*q^8*k2*j5)))))

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

theorem read_H6 : read55 h r formH6 =
    rawH6 (k h) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[3] (k h)) (δ^[4] (k h)) (δ^[5] (k h)) (δ^[2] (j h)) (δ^[3] (j h)) (δ^[4] (j h)) (δ^[5] (j h)) := rfl

theorem scale_H6 {F : Type} [Field F] (q k1 k2 k3 k4 k5 j2 j3 j4 j5 z ε : F) :
    ε^7*z^5*rawH6 q k1 k2 k3 k4 k5 j2 j3 j4 j5 =
    normH6 q (ε*k1) (ε^2*z*k2) (ε^3*z^2*k3) (ε^4*z^3*k4) (ε^5*z^4*k5) (ε^2*z*j2) (ε^3*z^2*j3) (ε^4*z^3*j4) (ε^5*z^4*j5) z := by
  unfold rawH6 normH6
  ring

theorem transfer_H6 {F : Type} [Field F] {O : ValuationSubring F} {q k1 k2 k3 k4 k5 j2 j3 j4 j5 z : F}
    {rq rk1 rk2 rk3 rk4 rk5 rj2 rj3 rj4 rj5 rz : ResidueField O}
    (hq : Reduces O q rq)
    (hk1 : Reduces O k1 rk1)
    (hk2 : Reduces O k2 rk2)
    (hk3 : Reduces O k3 rk3)
    (hk4 : Reduces O k4 rk4)
    (hk5 : Reduces O k5 rk5)
    (hj2 : Reduces O j2 rj2)
    (hj3 : Reduces O j3 rj3)
    (hj4 : Reduces O j4 rj4)
    (hj5 : Reduces O j5 rj5)
    (hz : Reduces O z rz) :
    Reduces O (normH6 q k1 k2 k3 k4 k5 j2 j3 j4 j5 z)
      (normH6 rq rk1 rk2 rk3 rk4 rk5 rj2 rj3 rj4 rj5 rz) := by
  exact (((((((((num57 O 232).mul (hq.pow 4)).mul (hk1.pow 5)).mul hj2).mul (hz.pow 4)).add
    (((((((num57 O 684).mul (hq.pow 5)).mul (hk1.pow 3)).mul hk2).mul hj2).mul (hz.pow 3)).neg)).add
    (((((((num57 O 440).mul (hq.pow 6)).mul hk1).mul (hk2.pow 2)).mul hj2).mul (hz.pow 2)).add
    ((((((num57 O 220).mul (hq.pow 6)).mul (hk1.pow 2)).mul hk3).mul hj2).mul (hz.pow 2)))).add
    ((((((((num57 O 72).mul (hq.pow 7)).mul hk2).mul hk3).mul hj2).mul hz).add
    ((((((num57 O 14).mul (hq.pow 7)).mul hk1).mul hk4).mul hj2).mul hz)).add
    ((((((num57 O 6).mul (hq.pow 8)).mul hk5).mul hj2).neg).add
    (((((((num57 O 48).mul (hq.pow 12)).mul hk1).mul (hj2.pow 3)).mul (hz.pow 2)).neg).add
    ((((((num57 O 76).mul (hq.pow 5)).mul (hk1.pow 4)).mul hj3).mul (hz.pow 3)).neg))))).add
    (((((((((num57 O 164).mul (hq.pow 6)).mul (hk1.pow 2)).mul hk2).mul hj3).mul (hz.pow 2)).add
    (((((num57 O 88).mul (hq.pow 7)).mul (hk2.pow 2)).mul hj3).mul hz)).add
    (((((((num57 O 84).mul (hq.pow 7)).mul hk1).mul hk3).mul hj3).mul hz).add
    ((((((num57 O 4).mul (hq.pow 8)).mul hk4).mul hj3).neg).add
    ((((((num57 O 14).mul (hq.pow 13)).mul (hj2.pow 2)).mul hj3).mul hz).neg)))).add
    (((((((num57 O 12).mul (hq.pow 6)).mul (hk1.pow 3)).mul hj4).mul (hz.pow 2)).add
    ((((((num57 O 96).mul (hq.pow 7)).mul hk1).mul hk2).mul hj4).mul hz)).add
    (((((num57 O 4).mul (hq.pow 8)).mul hk3).mul hj4).add
    ((((((num57 O 18).mul (hq.pow 7)).mul (hk1.pow 2)).mul hj5).mul hz).add
    ((((num57 O 6).mul (hq.pow 8)).mul hk2).mul hj5))))))

end QSR.Integration.Ord.AxisField.Fast
