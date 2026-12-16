import Codes63
import Rate57
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000

noncomputable def rawP7 {F : Type} [Field F] (q k1 k2 k3 k4 k5 k6 j2 j3 j4 j5 j6 : F) : F :=
  (((((((↑(32:ℕ):F)*(↑(1024:ℕ):F)+(↑(832:ℕ):F))*k1^8+
    (-(((↑(122:ℕ):F)*(↑(1024:ℕ):F)+(↑(832:ℕ):F))*q*k1^6*k2)))+
    (((↑(142:ℕ):F)*(↑(1024:ℕ):F)+(↑(992:ℕ):F))*q^2*k1^4*k2^2+
    (-(((↑(52:ℕ):F)*(↑(1024:ℕ):F)+(↑(992:ℕ):F))*q^3*k1^2*k2^3))))+
    ((3120*q^4*k2^4+
    ((↑(35:ℕ):F)*(↑(1024:ℕ):F)+(↑(960:ℕ):F))*q^2*k1^5*k3)+
    ((-(((↑(66:ℕ):F)*(↑(1024:ℕ):F)+(↑(256:ℕ):F))*q^3*k1^3*k2*k3))+
    (((↑(22:ℕ):F)*(↑(1024:ℕ):F)+(↑(752:ℕ):F))*q^4*k1*k2^2*k3+
    ((↑(7:ℕ):F)*(↑(1024:ℕ):F)+(↑(32:ℕ):F))*q^4*k1^2*k3^2))))+
    ((((-(2160*q^5*k2*k3^2))+
    (-(((↑(7:ℕ):F)*(↑(1024:ℕ):F)+(↑(352:ℕ):F))*q^3*k1^4*k4)))+
    (((↑(9:ℕ):F)*(↑(1024:ℕ):F)+(↑(984:ℕ):F))*q^4*k1^2*k2*k4+
    (-(1520*q^5*k2^2*k4))))+
    (((-(1840*q^5*k1*k3*k4))+
    80*q^6*k4^2)+
    (1120*q^4*k1^3*k5+
    ((-(976*q^5*k1*k2*k5))+
    120*q^6*k3*k5)))))+
    (((((-(120*q^5*k1^2*k6))+
    48*q^6*k2*k6)+
    (432*q^8*k1^4*j2^2+
    2784*q^9*k1^2*k2*j2^2))+
    ((744*q^10*k2^2*j2^2+
    1056*q^10*k1*k3*j2^2)+
    (104*q^11*k4*j2^2+
    (2064*q^9*k1^3*j2*j3+
    3288*q^10*k1*k2*j2*j3))))+
    (((408*q^11*k3*j2*j3+
    888*q^10*k1^2*j3^2)+
    (312*q^11*k2*j3^2+
    (1184*q^10*k1^2*j2*j4+
    416*q^11*k2*j2*j4)))+
    ((440*q^11*k1*j3*j4+
    20*q^12*j4^2)+
    (220*q^11*k1*j2*j5+
    (30*q^12*j3*j5+
    12*q^12*j2*j6))))))

noncomputable def normP7 {F : Type} [Field F] (q k1 k2 k3 k4 k5 k6 j2 j3 j4 j5 j6 z : F) : F :=
  (((((33600*k1^8*z^6+
    (-(125760*q*k1^6*k2*z^5)))+
    (146400*q^2*k1^4*k2^2*z^4+
    (-(54240*q^3*k1^2*k2^3*z^3))))+
    ((3120*q^4*k2^4*z^2+
    36800*q^2*k1^5*k3*z^4)+
    ((-(67840*q^3*k1^3*k2*k3*z^3))+
    (23280*q^4*k1*k2^2*k3*z^2+
    7200*q^4*k1^2*k3^2*z^2))))+
    ((((-(2160*q^5*k2*k3^2*z))+
    (-(7520*q^3*k1^4*k4*z^3)))+
    (10200*q^4*k1^2*k2*k4*z^2+
    (-(1520*q^5*k2^2*k4*z))))+
    (((-(1840*q^5*k1*k3*k4*z))+
    80*q^6*k4^2)+
    (1120*q^4*k1^3*k5*z^2+
    ((-(976*q^5*k1*k2*k5*z))+
    120*q^6*k3*k5)))))+
    (((((-(120*q^5*k1^2*k6*z))+
    48*q^6*k2*k6)+
    (432*q^8*k1^4*j2^2*z^4+
    2784*q^9*k1^2*k2*j2^2*z^3))+
    ((744*q^10*k2^2*j2^2*z^2+
    1056*q^10*k1*k3*j2^2*z^2)+
    (104*q^11*k4*j2^2*z+
    (2064*q^9*k1^3*j2*j3*z^3+
    3288*q^10*k1*k2*j2*j3*z^2))))+
    (((408*q^11*k3*j2*j3*z+
    888*q^10*k1^2*j3^2*z^2)+
    (312*q^11*k2*j3^2*z+
    (1184*q^10*k1^2*j2*j4*z^2+
    416*q^11*k2*j2*j4*z)))+
    ((440*q^11*k1*j3*j4*z+
    20*q^12*j4^2)+
    (220*q^11*k1*j2*j5*z+
    (30*q^12*j3*j5+
    12*q^12*j2*j6))))))

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

theorem read_P7 : read55 h r formP7 =
    rawP7 (k h) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[3] (k h)) (δ^[4] (k h)) (δ^[5] (k h)) (δ^[6] (k h)) (δ^[2] (j h)) (δ^[3] (j h)) (δ^[4] (j h)) (δ^[5] (j h)) (δ^[6] (j h)) := rfl

theorem scale_P7 {F : Type} [Field F] (q k1 k2 k3 k4 k5 k6 j2 j3 j4 j5 j6 z ε : F) :
    ε^8*z^6*rawP7 q k1 k2 k3 k4 k5 k6 j2 j3 j4 j5 j6 =
    normP7 q (ε*k1) (ε^2*z*k2) (ε^3*z^2*k3) (ε^4*z^3*k4) (ε^5*z^4*k5) (ε^6*z^5*k6) (ε^2*z*j2) (ε^3*z^2*j3) (ε^4*z^3*j4) (ε^5*z^4*j5) (ε^6*z^5*j6) z := by
  unfold rawP7 normP7
  ring

theorem transfer_P7 {F : Type} [Field F] {O : ValuationSubring F} {q k1 k2 k3 k4 k5 k6 j2 j3 j4 j5 j6 z : F}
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
    Reduces O (normP7 q k1 k2 k3 k4 k5 k6 j2 j3 j4 j5 j6 z)
      (normP7 rq rk1 rk2 rk3 rk4 rk5 rk6 rj2 rj3 rj4 rj5 rj6 rz) := by
  exact ((((((((num57 O 33600).mul (hk1.pow 8)).mul (hz.pow 6)).add
    ((((((num57 O 125760).mul hq).mul (hk1.pow 6)).mul hk2).mul (hz.pow 5)).neg)).add
    ((((((num57 O 146400).mul (hq.pow 2)).mul (hk1.pow 4)).mul (hk2.pow 2)).mul (hz.pow 4)).add
    ((((((num57 O 54240).mul (hq.pow 3)).mul (hk1.pow 2)).mul (hk2.pow 3)).mul (hz.pow 3)).neg))).add
    ((((((num57 O 3120).mul (hq.pow 4)).mul (hk2.pow 4)).mul (hz.pow 2)).add
    (((((num57 O 36800).mul (hq.pow 2)).mul (hk1.pow 5)).mul hk3).mul (hz.pow 4))).add
    ((((((((num57 O 67840).mul (hq.pow 3)).mul (hk1.pow 3)).mul hk2).mul hk3).mul (hz.pow 3)).neg).add
    (((((((num57 O 23280).mul (hq.pow 4)).mul hk1).mul (hk2.pow 2)).mul hk3).mul (hz.pow 2)).add
    (((((num57 O 7200).mul (hq.pow 4)).mul (hk1.pow 2)).mul (hk3.pow 2)).mul (hz.pow 2)))))).add
    (((((((((num57 O 2160).mul (hq.pow 5)).mul hk2).mul (hk3.pow 2)).mul hz).neg).add
    ((((((num57 O 7520).mul (hq.pow 3)).mul (hk1.pow 4)).mul hk4).mul (hz.pow 3)).neg)).add
    (((((((num57 O 10200).mul (hq.pow 4)).mul (hk1.pow 2)).mul hk2).mul hk4).mul (hz.pow 2)).add
    ((((((num57 O 1520).mul (hq.pow 5)).mul (hk2.pow 2)).mul hk4).mul hz).neg))).add
    (((((((((num57 O 1840).mul (hq.pow 5)).mul hk1).mul hk3).mul hk4).mul hz).neg).add
    (((num57 O 80).mul (hq.pow 6)).mul (hk4.pow 2))).add
    ((((((num57 O 1120).mul (hq.pow 4)).mul (hk1.pow 3)).mul hk5).mul (hz.pow 2)).add
    ((((((((num57 O 976).mul (hq.pow 5)).mul hk1).mul hk2).mul hk5).mul hz).neg).add
    ((((num57 O 120).mul (hq.pow 6)).mul hk3).mul hk5)))))).add
    ((((((((((num57 O 120).mul (hq.pow 5)).mul (hk1.pow 2)).mul hk6).mul hz).neg).add
    ((((num57 O 48).mul (hq.pow 6)).mul hk2).mul hk6)).add
    ((((((num57 O 432).mul (hq.pow 8)).mul (hk1.pow 4)).mul (hj2.pow 2)).mul (hz.pow 4)).add
    ((((((num57 O 2784).mul (hq.pow 9)).mul (hk1.pow 2)).mul hk2).mul (hj2.pow 2)).mul (hz.pow 3)))).add
    (((((((num57 O 744).mul (hq.pow 10)).mul (hk2.pow 2)).mul (hj2.pow 2)).mul (hz.pow 2)).add
    ((((((num57 O 1056).mul (hq.pow 10)).mul hk1).mul hk3).mul (hj2.pow 2)).mul (hz.pow 2))).add
    ((((((num57 O 104).mul (hq.pow 11)).mul hk4).mul (hj2.pow 2)).mul hz).add
    (((((((num57 O 2064).mul (hq.pow 9)).mul (hk1.pow 3)).mul hj2).mul hj3).mul (hz.pow 3)).add
    (((((((num57 O 3288).mul (hq.pow 10)).mul hk1).mul hk2).mul hj2).mul hj3).mul (hz.pow 2)))))).add
    (((((((((num57 O 408).mul (hq.pow 11)).mul hk3).mul hj2).mul hj3).mul hz).add
    (((((num57 O 888).mul (hq.pow 10)).mul (hk1.pow 2)).mul (hj3.pow 2)).mul (hz.pow 2))).add
    ((((((num57 O 312).mul (hq.pow 11)).mul hk2).mul (hj3.pow 2)).mul hz).add
    (((((((num57 O 1184).mul (hq.pow 10)).mul (hk1.pow 2)).mul hj2).mul hj4).mul (hz.pow 2)).add
    ((((((num57 O 416).mul (hq.pow 11)).mul hk2).mul hj2).mul hj4).mul hz)))).add
    ((((((((num57 O 440).mul (hq.pow 11)).mul hk1).mul hj3).mul hj4).mul hz).add
    (((num57 O 20).mul (hq.pow 12)).mul (hj4.pow 2))).add
    (((((((num57 O 220).mul (hq.pow 11)).mul hk1).mul hj2).mul hj5).mul hz).add
    (((((num57 O 30).mul (hq.pow 12)).mul hj3).mul hj5).add
    ((((num57 O 12).mul (hq.pow 12)).mul hj2).mul hj6)))))))

end QSR.Integration.Ord.AxisField.Fast
