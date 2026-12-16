import Codes58
import Rate57
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000

noncomputable def rawH5 {F : Type} [Field F] (q k1 k2 k3 k4 j2 j3 j4 : F) : F :=
  ((((-(64*q^5*k1^4*j2))+
    128*q^6*k1^2*k2*j2)+
    (28*q^7*k2^2*j2+
    (24*q^7*k1*k3*j2+
    (-(4*q^8*k4*j2)))))+
    (((-(2*q^13*j2^3))+
    12*q^6*k1^3*j3)+
    (60*q^7*k1*k2*j3+
    (16*q^7*k1^2*j4+
    4*q^8*k2*j4))))

noncomputable def normH5 {F : Type} [Field F] (q k1 k2 k3 k4 j2 j3 j4 z : F) : F :=
  ((((-(64*q^5*k1^4*j2*z^3))+
    128*q^6*k1^2*k2*j2*z^2)+
    (28*q^7*k2^2*j2*z+
    (24*q^7*k1*k3*j2*z+
    (-(4*q^8*k4*j2)))))+
    (((-(2*q^13*j2^3*z))+
    12*q^6*k1^3*j3*z^2)+
    (60*q^7*k1*k2*j3*z+
    (16*q^7*k1^2*j4*z+
    4*q^8*k2*j4))))

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

theorem read_H5 : read55 h r formH5 =
    rawH5 (k h) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[3] (k h)) (δ^[4] (k h)) (δ^[2] (j h)) (δ^[3] (j h)) (δ^[4] (j h)) := rfl

theorem scale_H5 {F : Type} [Field F] (q k1 k2 k3 k4 j2 j3 j4 z ε : F) :
    ε^6*z^4*rawH5 q k1 k2 k3 k4 j2 j3 j4 =
    normH5 q (ε*k1) (ε^2*z*k2) (ε^3*z^2*k3) (ε^4*z^3*k4) (ε^2*z*j2) (ε^3*z^2*j3) (ε^4*z^3*j4) z := by
  unfold rawH5 normH5
  ring

theorem transfer_H5 {F : Type} [Field F] {O : ValuationSubring F} {q k1 k2 k3 k4 j2 j3 j4 z : F}
    {rq rk1 rk2 rk3 rk4 rj2 rj3 rj4 rz : ResidueField O}
    (hq : Reduces O q rq)
    (hk1 : Reduces O k1 rk1)
    (hk2 : Reduces O k2 rk2)
    (hk3 : Reduces O k3 rk3)
    (hk4 : Reduces O k4 rk4)
    (hj2 : Reduces O j2 rj2)
    (hj3 : Reduces O j3 rj3)
    (hj4 : Reduces O j4 rj4)
    (hz : Reduces O z rz) :
    Reduces O (normH5 q k1 k2 k3 k4 j2 j3 j4 z)
      (normH5 rq rk1 rk2 rk3 rk4 rj2 rj3 rj4 rz) := by
  exact (((((((((num57 O 64).mul (hq.pow 5)).mul (hk1.pow 4)).mul hj2).mul (hz.pow 3)).neg).add
    ((((((num57 O 128).mul (hq.pow 6)).mul (hk1.pow 2)).mul hk2).mul hj2).mul (hz.pow 2))).add
    ((((((num57 O 28).mul (hq.pow 7)).mul (hk2.pow 2)).mul hj2).mul hz).add
    (((((((num57 O 24).mul (hq.pow 7)).mul hk1).mul hk3).mul hj2).mul hz).add
    (((((num57 O 4).mul (hq.pow 8)).mul hk4).mul hj2).neg)))).add
    (((((((num57 O 2).mul (hq.pow 13)).mul (hj2.pow 3)).mul hz).neg).add
    (((((num57 O 12).mul (hq.pow 6)).mul (hk1.pow 3)).mul hj3).mul (hz.pow 2))).add
    (((((((num57 O 60).mul (hq.pow 7)).mul hk1).mul hk2).mul hj3).mul hz).add
    ((((((num57 O 16).mul (hq.pow 7)).mul (hk1.pow 2)).mul hj4).mul hz).add
    ((((num57 O 4).mul (hq.pow 8)).mul hk2).mul hj4)))))

end QSR.Integration.Ord.AxisField.Fast
