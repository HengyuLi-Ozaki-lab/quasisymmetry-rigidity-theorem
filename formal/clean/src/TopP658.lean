import Codes58
import Rate57
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000

noncomputable def rawP6 {F : Type} [Field F] (q k1 k2 k3 k4 k5 j2 j3 j4 j5 : F) : F :=
  (((((-(4800*k1^7))+
    15360*q*k1^5*k2)+
    ((-(13920*q^2*k1^3*k2^2))+
    (3120*q^3*k1*k2^3+
    (-(4288*q^2*k1^4*k3)))))+
    ((5712*q^3*k1^2*k2*k3+
    ((-(832*q^4*k2^2*k3))+
    (-(496*q^4*k1*k3^2))))+
    (808*q^3*k1^3*k4+
    ((-(688*q^4*k1*k2*k4))+
    80*q^5*k3*k4))))+
    ((((-(104*q^4*k1^2*k5))+
    40*q^5*k2*k5)+
    (312*q^8*k1^3*j2^2+
    (516*q^9*k1*k2*j2^2+
    68*q^10*k3*j2^2)))+
    ((564*q^9*k1^2*j2*j3+
    (204*q^10*k2*j2*j3+
    108*q^10*k1*j3^2))+
    (144*q^10*k1*j2*j4+
    (20*q^11*j3*j4+
    10*q^11*j2*j5)))))

noncomputable def normP6 {F : Type} [Field F] (q k1 k2 k3 k4 k5 j2 j3 j4 j5 z : F) : F :=
  (((((-(4800*k1^7*z^5))+
    15360*q*k1^5*k2*z^4)+
    ((-(13920*q^2*k1^3*k2^2*z^3))+
    (3120*q^3*k1*k2^3*z^2+
    (-(4288*q^2*k1^4*k3*z^3)))))+
    ((5712*q^3*k1^2*k2*k3*z^2+
    ((-(832*q^4*k2^2*k3*z))+
    (-(496*q^4*k1*k3^2*z))))+
    (808*q^3*k1^3*k4*z^2+
    ((-(688*q^4*k1*k2*k4*z))+
    80*q^5*k3*k4))))+
    ((((-(104*q^4*k1^2*k5*z))+
    40*q^5*k2*k5)+
    (312*q^8*k1^3*j2^2*z^3+
    (516*q^9*k1*k2*j2^2*z^2+
    68*q^10*k3*j2^2*z)))+
    ((564*q^9*k1^2*j2*j3*z^2+
    (204*q^10*k2*j2*j3*z+
    108*q^10*k1*j3^2*z))+
    (144*q^10*k1*j2*j4*z+
    (20*q^11*j3*j4+
    10*q^11*j2*j5)))))

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

theorem read_P6 : read55 h r formP6 =
    rawP6 (k h) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[3] (k h)) (δ^[4] (k h)) (δ^[5] (k h)) (δ^[2] (j h)) (δ^[3] (j h)) (δ^[4] (j h)) (δ^[5] (j h)) := rfl

theorem scale_P6 {F : Type} [Field F] (q k1 k2 k3 k4 k5 j2 j3 j4 j5 z ε : F) :
    ε^7*z^5*rawP6 q k1 k2 k3 k4 k5 j2 j3 j4 j5 =
    normP6 q (ε*k1) (ε^2*z*k2) (ε^3*z^2*k3) (ε^4*z^3*k4) (ε^5*z^4*k5) (ε^2*z*j2) (ε^3*z^2*j3) (ε^4*z^3*j4) (ε^5*z^4*j5) z := by
  unfold rawP6 normP6
  ring

theorem transfer_P6 {F : Type} [Field F] {O : ValuationSubring F} {q k1 k2 k3 k4 k5 j2 j3 j4 j5 z : F}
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
    Reduces O (normP6 q k1 k2 k3 k4 k5 j2 j3 j4 j5 z)
      (normP6 rq rk1 rk2 rk3 rk4 rk5 rj2 rj3 rj4 rj5 rz) := by
  exact ((((((((num57 O 4800).mul (hk1.pow 7)).mul (hz.pow 5)).neg).add
    (((((num57 O 15360).mul hq).mul (hk1.pow 5)).mul hk2).mul (hz.pow 4))).add
    (((((((num57 O 13920).mul (hq.pow 2)).mul (hk1.pow 3)).mul (hk2.pow 2)).mul (hz.pow 3)).neg).add
    ((((((num57 O 3120).mul (hq.pow 3)).mul hk1).mul (hk2.pow 3)).mul (hz.pow 2)).add
    ((((((num57 O 4288).mul (hq.pow 2)).mul (hk1.pow 4)).mul hk3).mul (hz.pow 3)).neg)))).add
    ((((((((num57 O 5712).mul (hq.pow 3)).mul (hk1.pow 2)).mul hk2).mul hk3).mul (hz.pow 2)).add
    (((((((num57 O 832).mul (hq.pow 4)).mul (hk2.pow 2)).mul hk3).mul hz).neg).add
    ((((((num57 O 496).mul (hq.pow 4)).mul hk1).mul (hk3.pow 2)).mul hz).neg))).add
    ((((((num57 O 808).mul (hq.pow 3)).mul (hk1.pow 3)).mul hk4).mul (hz.pow 2)).add
    ((((((((num57 O 688).mul (hq.pow 4)).mul hk1).mul hk2).mul hk4).mul hz).neg).add
    ((((num57 O 80).mul (hq.pow 5)).mul hk3).mul hk4))))).add
    (((((((((num57 O 104).mul (hq.pow 4)).mul (hk1.pow 2)).mul hk5).mul hz).neg).add
    ((((num57 O 40).mul (hq.pow 5)).mul hk2).mul hk5)).add
    ((((((num57 O 312).mul (hq.pow 8)).mul (hk1.pow 3)).mul (hj2.pow 2)).mul (hz.pow 3)).add
    (((((((num57 O 516).mul (hq.pow 9)).mul hk1).mul hk2).mul (hj2.pow 2)).mul (hz.pow 2)).add
    (((((num57 O 68).mul (hq.pow 10)).mul hk3).mul (hj2.pow 2)).mul hz)))).add
    ((((((((num57 O 564).mul (hq.pow 9)).mul (hk1.pow 2)).mul hj2).mul hj3).mul (hz.pow 2)).add
    (((((((num57 O 204).mul (hq.pow 10)).mul hk2).mul hj2).mul hj3).mul hz).add
    (((((num57 O 108).mul (hq.pow 10)).mul hk1).mul (hj3.pow 2)).mul hz))).add
    (((((((num57 O 144).mul (hq.pow 10)).mul hk1).mul hj2).mul hj4).mul hz).add
    (((((num57 O 20).mul (hq.pow 11)).mul hj3).mul hj4).add
    ((((num57 O 10).mul (hq.pow 11)).mul hj2).mul hj5))))))

end QSR.Integration.Ord.AxisField.Fast
