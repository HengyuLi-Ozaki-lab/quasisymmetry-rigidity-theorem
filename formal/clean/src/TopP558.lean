import Codes58
import Rate57
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000

noncomputable def rawP5 {F : Type} [Field F] (q k1 k2 k3 k4 j2 j3 j4 : F) : F :=
  (((800*q*k1^6+
    ((-(2112*q^2*k1^4*k2))+
    1368*q^3*k1^2*k2^2))+
    (((-(128*q^4*k2^3))+
    544*q^3*k1^3*k3)+
    ((-(448*q^4*k1*k2*k3))+
    24*q^5*k3^2)))+
    (((-(88*q^4*k1^2*k4))+
    (32*q^5*k2*k4+
    104*q^9*k1^2*j2^2))+
    ((40*q^10*k2*j2^2+
    84*q^10*k1*j2*j3)+
    (6*q^11*j3^2+
    8*q^11*j2*j4))))

noncomputable def normP5 {F : Type} [Field F] (q k1 k2 k3 k4 j2 j3 j4 z : F) : F :=
  (((800*q*k1^6*z^4+
    ((-(2112*q^2*k1^4*k2*z^3))+
    1368*q^3*k1^2*k2^2*z^2))+
    (((-(128*q^4*k2^3*z))+
    544*q^3*k1^3*k3*z^2)+
    ((-(448*q^4*k1*k2*k3*z))+
    24*q^5*k3^2)))+
    (((-(88*q^4*k1^2*k4*z))+
    (32*q^5*k2*k4+
    104*q^9*k1^2*j2^2*z^2))+
    ((40*q^10*k2*j2^2*z+
    84*q^10*k1*j2*j3*z)+
    (6*q^11*j3^2+
    8*q^11*j2*j4))))

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

theorem read_P5 : read55 h r formP5 =
    rawP5 (k h) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[3] (k h)) (δ^[4] (k h)) (δ^[2] (j h)) (δ^[3] (j h)) (δ^[4] (j h)) := rfl

theorem scale_P5 {F : Type} [Field F] (q k1 k2 k3 k4 j2 j3 j4 z ε : F) :
    ε^6*z^4*rawP5 q k1 k2 k3 k4 j2 j3 j4 =
    normP5 q (ε*k1) (ε^2*z*k2) (ε^3*z^2*k3) (ε^4*z^3*k4) (ε^2*z*j2) (ε^3*z^2*j3) (ε^4*z^3*j4) z := by
  unfold rawP5 normP5
  ring

theorem transfer_P5 {F : Type} [Field F] {O : ValuationSubring F} {q k1 k2 k3 k4 j2 j3 j4 z : F}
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
    Reduces O (normP5 q k1 k2 k3 k4 j2 j3 j4 z)
      (normP5 rq rk1 rk2 rk3 rk4 rj2 rj3 rj4 rz) := by
  exact (((((((num57 O 800).mul hq).mul (hk1.pow 6)).mul (hz.pow 4)).add
    (((((((num57 O 2112).mul (hq.pow 2)).mul (hk1.pow 4)).mul hk2).mul (hz.pow 3)).neg).add
    (((((num57 O 1368).mul (hq.pow 3)).mul (hk1.pow 2)).mul (hk2.pow 2)).mul (hz.pow 2)))).add
    (((((((num57 O 128).mul (hq.pow 4)).mul (hk2.pow 3)).mul hz).neg).add
    (((((num57 O 544).mul (hq.pow 3)).mul (hk1.pow 3)).mul hk3).mul (hz.pow 2))).add
    ((((((((num57 O 448).mul (hq.pow 4)).mul hk1).mul hk2).mul hk3).mul hz).neg).add
    (((num57 O 24).mul (hq.pow 5)).mul (hk3.pow 2))))).add
    ((((((((num57 O 88).mul (hq.pow 4)).mul (hk1.pow 2)).mul hk4).mul hz).neg).add
    (((((num57 O 32).mul (hq.pow 5)).mul hk2).mul hk4).add
    (((((num57 O 104).mul (hq.pow 9)).mul (hk1.pow 2)).mul (hj2.pow 2)).mul (hz.pow 2)))).add
    (((((((num57 O 40).mul (hq.pow 10)).mul hk2).mul (hj2.pow 2)).mul hz).add
    ((((((num57 O 84).mul (hq.pow 10)).mul hk1).mul hj2).mul hj3).mul hz)).add
    ((((num57 O 6).mul (hq.pow 11)).mul (hj3.pow 2)).add
    ((((num57 O 8).mul (hq.pow 11)).mul hj2).mul hj4)))))

end QSR.Integration.Ord.AxisField.Fast
