import Code60_1
import Rate57
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16000000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)


noncomputable def raw_block1_0 {F : Type} [Field F] (q j a b l k1 k2 : F) : F :=
  (((((-(((↑(562:ℕ):F)*(↑(1024:ℕ):F)+(↑(512:ℕ):F))*a*k1^10))+
    (-(((↑(106:ℕ):F)*(↑(1024:ℕ):F)+(↑(256:ℕ):F))*q^4*j^2*a*k1^10)))+
    ((-(((↑(93:ℕ):F)*(↑(1024:ℕ):F)+(↑(768:ℕ):F))*q^4*b*k1^10))+
    (-(((↑(78:ℕ):F)*(↑(1024:ℕ):F)+(↑(768:ℕ):F))*q^2*l*k1^10))))+
    ((((↑(1898:ℕ):F)*(↑(1024:ℕ):F)+(↑(512:ℕ):F))*q*a*k1^8*k2+
    ((↑(580:ℕ):F)*(↑(1024:ℕ):F)+(↑(896:ℕ):F))*q^5*j^2*a*k1^8*k2)+
    (((↑(513:ℕ):F)*(↑(1024:ℕ):F)+(↑(0:ℕ):F))*q^5*b*k1^8*k2+
    (((↑(351:ℕ):F)*(↑(1024:ℕ):F)+(↑(576:ℕ):F))*q^3*l*k1^8*k2+
    (-(((↑(1954:ℕ):F)*(↑(1024:ℕ):F)+(↑(768:ℕ):F))*q^2*a*k1^6*k2^2))))))+
    ((((-(((↑(1048:ℕ):F)*(↑(1024:ℕ):F)+(↑(416:ℕ):F))*q^6*j^2*a*k1^6*k2^2))+
    (-(((↑(927:ℕ):F)*(↑(1024:ℕ):F)+(↑(576:ℕ):F))*q^6*b*k1^6*k2^2)))+
    ((-(((↑(514:ℕ):F)*(↑(1024:ℕ):F)+(↑(224:ℕ):F))*q^4*l*k1^6*k2^2))+
    ((↑(621:ℕ):F)*(↑(1024:ℕ):F)+(↑(64:ℕ):F))*q^3*a*k1^4*k2^3))+
    ((((↑(691:ℕ):F)*(↑(1024:ℕ):F)+(↑(320:ℕ):F))*q^7*j^2*a*k1^4*k2^3+
    ((↑(614:ℕ):F)*(↑(1024:ℕ):F)+(↑(256:ℕ):F))*q^7*b*k1^4*k2^3)+
    (((↑(270:ℕ):F)*(↑(1024:ℕ):F)+(↑(192:ℕ):F))*q^5*l*k1^4*k2^3+
    ((-(((↑(29:ℕ):F)*(↑(1024:ℕ):F)+(↑(928:ℕ):F))*q^4*a*k1^2*k2^4))+
    (-(((↑(121:ℕ):F)*(↑(1024:ℕ):F)+(↑(704:ℕ):F))*q^8*j^2*a*k1^2*k2^4)))))))

theorem read_block1_0 : read55 h r block1_0 = raw_block1_0 (k h) (j h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (δ^[1] (k h)) (δ^[2] (k h)) := rfl

theorem rate_block1_0 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 ε z : F}
    {ra rb rl rz : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hk2 : Reduces O (ε^2*z*k2) 0)
    (hz : Reduces O z rz) :
    Reduces O (ε^10 * z^5 * raw_block1_0 q j a b l k1 k2)
      ((-(576000*ra*rz^5))+(-(96000*rb*rz^5))+(-(80640*rl*rz^5))) := by
  unfold raw_block1_0
  convert (((((((((num57 O 576000).mul ha).mul (hk1.pow 10)).mul (hz.pow 5)).neg).add
    (((((((num57 O 108800).mul (hq.pow 4)).mul (hj.pow 2)).mul ha).mul (hk1.pow 10)).mul (hz.pow 5)).neg)).add
    (((((((num57 O 96000).mul (hq.pow 4)).mul hb).mul (hk1.pow 10)).mul (hz.pow 5)).neg).add
    ((((((num57 O 80640).mul (hq.pow 2)).mul hl).mul (hk1.pow 10)).mul (hz.pow 5)).neg))).add
    ((((((((num57 O 1944064).mul hq).mul ha).mul (hk1.pow 8)).mul hk2).mul (hz.pow 4)).add
    (((((((num57 O 594816).mul (hq.pow 5)).mul (hj.pow 2)).mul ha).mul (hk1.pow 8)).mul hk2).mul (hz.pow 4))).add
    (((((((num57 O 525312).mul (hq.pow 5)).mul hb).mul (hk1.pow 8)).mul hk2).mul (hz.pow 4)).add
    (((((((num57 O 360000).mul (hq.pow 3)).mul hl).mul (hk1.pow 8)).mul hk2).mul (hz.pow 4)).add
    (((((((num57 O 2001664).mul (hq.pow 2)).mul ha).mul (hk1.pow 6)).mul (hk2.pow 2)).mul (hz.pow 3)).neg))))).add
    (((((((((((num57 O 1073568).mul (hq.pow 6)).mul (hj.pow 2)).mul ha).mul (hk1.pow 6)).mul (hk2.pow 2)).mul (hz.pow 3)).neg).add
    (((((((num57 O 949824).mul (hq.pow 6)).mul hb).mul (hk1.pow 6)).mul (hk2.pow 2)).mul (hz.pow 3)).neg)).add
    ((((((((num57 O 526560).mul (hq.pow 4)).mul hl).mul (hk1.pow 6)).mul (hk2.pow 2)).mul (hz.pow 3)).neg).add
    ((((((num57 O 635968).mul (hq.pow 3)).mul ha).mul (hk1.pow 4)).mul (hk2.pow 3)).mul (hz.pow 2)))).add
    (((((((((num57 O 707904).mul (hq.pow 7)).mul (hj.pow 2)).mul ha).mul (hk1.pow 4)).mul (hk2.pow 3)).mul (hz.pow 2)).add
    ((((((num57 O 628992).mul (hq.pow 7)).mul hb).mul (hk1.pow 4)).mul (hk2.pow 3)).mul (hz.pow 2))).add
    (((((((num57 O 276672).mul (hq.pow 5)).mul hl).mul (hk1.pow 4)).mul (hk2.pow 3)).mul (hz.pow 2)).add
    ((((((((num57 O 30624).mul (hq.pow 4)).mul ha).mul (hk1.pow 2)).mul (hk2.pow 4)).mul hz).neg).add
    ((((((((num57 O 124608).mul (hq.pow 8)).mul (hj.pow 2)).mul ha).mul (hk1.pow 2)).mul (hk2.pow 4)).mul hz).neg)))))) using 1 <;> ring

noncomputable def raw_block1_1 {F : Type} [Field F] (q j a b l k1 k2 k3 : F) : F :=
  (((((-(((↑(109:ℕ):F)*(↑(1024:ℕ):F)+(↑(704:ℕ):F))*q^8*b*k1^2*k2^4))+
    (-(((↑(36:ℕ):F)*(↑(1024:ℕ):F)+(↑(0:ℕ):F))*q^6*l*k1^2*k2^4)))+
    (1152*q^9*j^2*a*k2^5+
    1152*q^9*b*k2^5))+
    (((-(((↑(368:ℕ):F)*(↑(1024:ℕ):F)+(↑(704:ℕ):F))*q^2*a*k1^7*k3))+
    (-(((↑(144:ℕ):F)*(↑(1024:ℕ):F)+(↑(0:ℕ):F))*q^6*j^2*a*k1^7*k3)))+
    ((-(((↑(127:ℕ):F)*(↑(1024:ℕ):F)+(↑(128:ℕ):F))*q^6*b*k1^7*k3))+
    ((-(((↑(77:ℕ):F)*(↑(1024:ℕ):F)+(↑(832:ℕ):F))*q^4*l*k1^7*k3))+
    ((↑(577:ℕ):F)*(↑(1024:ℕ):F)+(↑(0:ℕ):F))*q^3*a*k1^5*k2*k3))))+
    (((((↑(398:ℕ):F)*(↑(1024:ℕ):F)+(↑(64:ℕ):F))*q^7*j^2*a*k1^5*k2*k3+
    ((↑(352:ℕ):F)*(↑(1024:ℕ):F)+(↑(128:ℕ):F))*q^7*b*k1^5*k2*k3)+
    (((↑(177:ℕ):F)*(↑(1024:ℕ):F)+(↑(960:ℕ):F))*q^5*l*k1^5*k2*k3+
    (-(((↑(149:ℕ):F)*(↑(1024:ℕ):F)+(↑(672:ℕ):F))*q^4*a*k1^3*k2^2*k3))))+
    (((-(((↑(248:ℕ):F)*(↑(1024:ℕ):F)+(↑(32:ℕ):F))*q^8*j^2*a*k1^3*k2^2*k3))+
    (-(((↑(220:ℕ):F)*(↑(1024:ℕ):F)+(↑(896:ℕ):F))*q^8*b*k1^3*k2^2*k3)))+
    ((-(((↑(87:ℕ):F)*(↑(1024:ℕ):F)+(↑(672:ℕ):F))*q^6*l*k1^3*k2^2*k3))+
    (((↑(17:ℕ):F)*(↑(1024:ℕ):F)+(↑(448:ℕ):F))*q^9*j^2*a*k1*k2^3*k3+
    ((↑(16:ℕ):F)*(↑(1024:ℕ):F)+(↑(128:ℕ):F))*q^9*b*k1*k2^3*k3)))))

theorem read_block1_1 : read55 h r block1_1 = raw_block1_1 (k h) (j h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[3] (k h)) := rfl

theorem rate_block1_1 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 k3 ε z : F}
    {ra rb rl rk3 rz : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hk2 : Reduces O (ε^2*z*k2) 0)
    (hk3 : Reduces O (ε^3*z^2*k3) rk3)
    (hz : Reduces O z rz) :
    Reduces O (ε^10 * z^5 * raw_block1_1 q j a b l k1 k2 k3)
      ((-(377536*ra*rk3*rz^3))+(-(130176*rb*rk3*rz^3))+(-(79680*rl*rk3*rz^3))) := by
  unfold raw_block1_1
  convert (((((((((((num57 O 112320).mul (hq.pow 8)).mul hb).mul (hk1.pow 2)).mul (hk2.pow 4)).mul hz).neg).add
    (((((((num57 O 36864).mul (hq.pow 6)).mul hl).mul (hk1.pow 2)).mul (hk2.pow 4)).mul hz).neg)).add
    ((((((num57 O 1152).mul (hq.pow 9)).mul (hj.pow 2)).mul ha).mul (hk2.pow 5)).add
    ((((num57 O 1152).mul (hq.pow 9)).mul hb).mul (hk2.pow 5)))).add
    (((((((((num57 O 377536).mul (hq.pow 2)).mul ha).mul (hk1.pow 7)).mul hk3).mul (hz.pow 3)).neg).add
    ((((((((num57 O 147456).mul (hq.pow 6)).mul (hj.pow 2)).mul ha).mul (hk1.pow 7)).mul hk3).mul (hz.pow 3)).neg)).add
    ((((((((num57 O 130176).mul (hq.pow 6)).mul hb).mul (hk1.pow 7)).mul hk3).mul (hz.pow 3)).neg).add
    ((((((((num57 O 79680).mul (hq.pow 4)).mul hl).mul (hk1.pow 7)).mul hk3).mul (hz.pow 3)).neg).add
    (((((((num57 O 590848).mul (hq.pow 3)).mul ha).mul (hk1.pow 5)).mul hk2).mul hk3).mul (hz.pow 2)))))).add
    (((((((((((num57 O 407616).mul (hq.pow 7)).mul (hj.pow 2)).mul ha).mul (hk1.pow 5)).mul hk2).mul hk3).mul (hz.pow 2)).add
    (((((((num57 O 360576).mul (hq.pow 7)).mul hb).mul (hk1.pow 5)).mul hk2).mul hk3).mul (hz.pow 2))).add
    ((((((((num57 O 182208).mul (hq.pow 5)).mul hl).mul (hk1.pow 5)).mul hk2).mul hk3).mul (hz.pow 2)).add
    ((((((((num57 O 153248).mul (hq.pow 4)).mul ha).mul (hk1.pow 3)).mul (hk2.pow 2)).mul hk3).mul hz).neg))).add
    (((((((((((num57 O 253984).mul (hq.pow 8)).mul (hj.pow 2)).mul ha).mul (hk1.pow 3)).mul (hk2.pow 2)).mul hk3).mul hz).neg).add
    ((((((((num57 O 226176).mul (hq.pow 8)).mul hb).mul (hk1.pow 3)).mul (hk2.pow 2)).mul hk3).mul hz).neg)).add
    (((((((((num57 O 89760).mul (hq.pow 6)).mul hl).mul (hk1.pow 3)).mul (hk2.pow 2)).mul hk3).mul hz).neg).add
    ((((((((num57 O 17856).mul (hq.pow 9)).mul (hj.pow 2)).mul ha).mul hk1).mul (hk2.pow 3)).mul hk3).add
    ((((((num57 O 16512).mul (hq.pow 9)).mul hb).mul hk1).mul (hk2.pow 3)).mul hk3)))))) using 1 <;> ring

noncomputable def raw_block1_2 {F : Type} [Field F] (q j a b l k1 k2 k3 k4 : F) : F :=
  ((((4032*q^7*l*k1*k2^3*k3+
    (-(((↑(36:ℕ):F)*(↑(1024:ℕ):F)+(↑(992:ℕ):F))*q^4*a*k1^4*k3^2)))+
    ((-(((↑(31:ℕ):F)*(↑(1024:ℕ):F)+(↑(96:ℕ):F))*q^8*j^2*a*k1^4*k3^2))+
    (-(((↑(27:ℕ):F)*(↑(1024:ℕ):F)+(↑(384:ℕ):F))*q^8*b*k1^4*k3^2))))+
    (((-(((↑(12:ℕ):F)*(↑(1024:ℕ):F)+(↑(288:ℕ):F))*q^6*l*k1^4*k3^2))+
    ((↑(4:ℕ):F)*(↑(1024:ℕ):F)+(↑(224:ℕ):F))*q^5*a*k1^2*k2*k3^2)+
    (((↑(15:ℕ):F)*(↑(1024:ℕ):F)+(↑(480:ℕ):F))*q^9*j^2*a*k1^2*k2*k3^2+
    (((↑(13:ℕ):F)*(↑(1024:ℕ):F)+(↑(896:ℕ):F))*q^9*b*k1^2*k2*k3^2+
    ((↑(4:ℕ):F)*(↑(1024:ℕ):F)+(↑(800:ℕ):F))*q^7*l*k1^2*k2*k3^2))))+
    (((((↑(53:ℕ):F)*(↑(1024:ℕ):F)+(↑(192:ℕ):F))*q^3*a*k1^6*k4+
    ((↑(20:ℕ):F)*(↑(1024:ℕ):F)+(↑(288:ℕ):F))*q^7*j^2*a*k1^6*k4)+
    (((↑(17:ℕ):F)*(↑(1024:ℕ):F)+(↑(832:ℕ):F))*q^7*b*k1^6*k4+
    ((↑(11:ℕ):F)*(↑(1024:ℕ):F)+(↑(736:ℕ):F))*q^5*l*k1^6*k4))+
    (((-(((↑(63:ℕ):F)*(↑(1024:ℕ):F)+(↑(544:ℕ):F))*q^4*a*k1^4*k2*k4))+
    (-(((↑(44:ℕ):F)*(↑(1024:ℕ):F)+(↑(736:ℕ):F))*q^8*j^2*a*k1^4*k2*k4)))+
    ((-(((↑(39:ℕ):F)*(↑(1024:ℕ):F)+(↑(192:ℕ):F))*q^8*b*k1^4*k2*k4))+
    ((-(((↑(20:ℕ):F)*(↑(1024:ℕ):F)+(↑(160:ℕ):F))*q^6*l*k1^4*k2*k4))+
    ((↑(7:ℕ):F)*(↑(1024:ℕ):F)+(↑(992:ℕ):F))*q^5*a*k1^2*k2^2*k4)))))

theorem read_block1_2 : read55 h r block1_2 = raw_block1_2 (k h) (j h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[3] (k h)) (δ^[4] (k h)) := rfl

theorem rate_block1_2 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 k3 k4 ε z : F}
    {ra rb rl rk3 rk4 rz : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hk2 : Reduces O (ε^2*z*k2) 0)
    (hk3 : Reduces O (ε^3*z^2*k3) rk3)
    (hk4 : Reduces O (ε^4*z^3*k4) rk4)
    (hz : Reduces O z rz) :
    Reduces O (ε^10 * z^5 * raw_block1_2 q j a b l k1 k2 k3 k4)
      ((-(37856*ra*rk3^2*rz))+(-(28032*rb*rk3^2*rz))+(-(12576*rl*rk3^2*rz))+54464*ra*rk4*rz^2+18240*rb*rk4*rz^2+12000*rl*rk4*rz^2) := by
  unfold raw_block1_2
  convert ((((((((((num57 O 4032).mul (hq.pow 7)).mul hl).mul hk1).mul (hk2.pow 3)).mul hk3).add
    (((((((num57 O 37856).mul (hq.pow 4)).mul ha).mul (hk1.pow 4)).mul (hk3.pow 2)).mul hz).neg)).add
    (((((((((num57 O 31840).mul (hq.pow 8)).mul (hj.pow 2)).mul ha).mul (hk1.pow 4)).mul (hk3.pow 2)).mul hz).neg).add
    (((((((num57 O 28032).mul (hq.pow 8)).mul hb).mul (hk1.pow 4)).mul (hk3.pow 2)).mul hz).neg))).add
    (((((((((num57 O 12576).mul (hq.pow 6)).mul hl).mul (hk1.pow 4)).mul (hk3.pow 2)).mul hz).neg).add
    ((((((num57 O 4320).mul (hq.pow 5)).mul ha).mul (hk1.pow 2)).mul hk2).mul (hk3.pow 2))).add
    ((((((((num57 O 15840).mul (hq.pow 9)).mul (hj.pow 2)).mul ha).mul (hk1.pow 2)).mul hk2).mul (hk3.pow 2)).add
    (((((((num57 O 14208).mul (hq.pow 9)).mul hb).mul (hk1.pow 2)).mul hk2).mul (hk3.pow 2)).add
    ((((((num57 O 4896).mul (hq.pow 7)).mul hl).mul (hk1.pow 2)).mul hk2).mul (hk3.pow 2)))))).add
    (((((((((num57 O 54464).mul (hq.pow 3)).mul ha).mul (hk1.pow 6)).mul hk4).mul (hz.pow 2)).add
    (((((((num57 O 20768).mul (hq.pow 7)).mul (hj.pow 2)).mul ha).mul (hk1.pow 6)).mul hk4).mul (hz.pow 2))).add
    (((((((num57 O 18240).mul (hq.pow 7)).mul hb).mul (hk1.pow 6)).mul hk4).mul (hz.pow 2)).add
    ((((((num57 O 12000).mul (hq.pow 5)).mul hl).mul (hk1.pow 6)).mul hk4).mul (hz.pow 2)))).add
    ((((((((((num57 O 65056).mul (hq.pow 4)).mul ha).mul (hk1.pow 4)).mul hk2).mul hk4).mul hz).neg).add
    (((((((((num57 O 45792).mul (hq.pow 8)).mul (hj.pow 2)).mul ha).mul (hk1.pow 4)).mul hk2).mul hk4).mul hz).neg)).add
    (((((((((num57 O 40128).mul (hq.pow 8)).mul hb).mul (hk1.pow 4)).mul hk2).mul hk4).mul hz).neg).add
    (((((((((num57 O 20640).mul (hq.pow 6)).mul hl).mul (hk1.pow 4)).mul hk2).mul hk4).mul hz).neg).add
    ((((((num57 O 8160).mul (hq.pow 5)).mul ha).mul (hk1.pow 2)).mul (hk2.pow 2)).mul hk4)))))) using 1 <;> ring

noncomputable def raw_block1_3 {F : Type} [Field F] (q j a b l k1 k2 k3 k4 k5 k6 : F) : F :=
  ((((((↑(14:ℕ):F)*(↑(1024:ℕ):F)+(↑(256:ℕ):F))*q^9*j^2*a*k1^2*k2^2*k4+
    ((↑(12:ℕ):F)*(↑(1024:ℕ):F)+(↑(576:ℕ):F))*q^9*b*k1^2*k2^2*k4)+
    (((↑(5:ℕ):F)*(↑(1024:ℕ):F)+(↑(64:ℕ):F))*q^7*l*k1^2*k2^2*k4+
    ((↑(5:ℕ):F)*(↑(1024:ℕ):F)+(↑(480:ℕ):F))*q^5*a*k1^3*k3*k4))+
    ((((↑(4:ℕ):F)*(↑(1024:ℕ):F)+(↑(288:ℕ):F))*q^9*j^2*a*k1^3*k3*k4+
    3840*q^9*b*k1^3*k3*k4)+
    (1632*q^7*l*k1^3*k3*k4+
    ((-(((↑(5:ℕ):F)*(↑(1024:ℕ):F)+(↑(800:ℕ):F))*q^4*a*k1^5*k5))+
    (-(2656*q^8*j^2*a*k1^5*k5))))))+
    ((((-(2304*q^8*b*k1^5*k5))+
    (-(1440*q^6*l*k1^5*k5)))+
    (((↑(4:ℕ):F)*(↑(1024:ℕ):F)+(↑(32:ℕ):F))*q^5*a*k1^3*k2*k5+
    3552*q^9*j^2*a*k1^3*k2*k5))+
    ((3072*q^9*b*k1^3*k2*k5+
    1440*q^7*l*k1^3*k2*k5)+
    (352*q^5*a*k1^4*k6+
    (224*q^9*j^2*a*k1^4*k6+
    192*q^9*b*k1^4*k6)))))

theorem read_block1_3 : read55 h r block1_3 = raw_block1_3 (k h) (j h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[3] (k h)) (δ^[4] (k h)) (δ^[5] (k h)) (δ^[6] (k h)) := rfl

theorem rate_block1_3 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 k3 k4 k5 k6 ε z : F}
    {ra rb rl rk3 rk4 rk5 rk6 rz : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hk2 : Reduces O (ε^2*z*k2) 0)
    (hk3 : Reduces O (ε^3*z^2*k3) rk3)
    (hk4 : Reduces O (ε^4*z^3*k4) rk4)
    (hk5 : Reduces O (ε^5*z^4*k5) rk5)
    (hk6 : Reduces O (ε^6*z^5*k6) rk6)
    (hz : Reduces O z rz) :
    Reduces O (ε^10 * z^5 * raw_block1_3 q j a b l k1 k2 k3 k4 k5 k6)
      (5600*ra*rk3*rk4+3840*rb*rk3*rk4+1632*rl*rk3*rk4+(-(5920*ra*rk5*rz))+(-(2304*rb*rk5*rz))+(-(1440*rl*rk5*rz))+352*ra*rk6+192*rb*rk6) := by
  unfold raw_block1_3
  convert (((((((((((num57 O 14592).mul (hq.pow 9)).mul (hj.pow 2)).mul ha).mul (hk1.pow 2)).mul (hk2.pow 2)).mul hk4).add
    ((((((num57 O 12864).mul (hq.pow 9)).mul hb).mul (hk1.pow 2)).mul (hk2.pow 2)).mul hk4)).add
    (((((((num57 O 5184).mul (hq.pow 7)).mul hl).mul (hk1.pow 2)).mul (hk2.pow 2)).mul hk4).add
    ((((((num57 O 5600).mul (hq.pow 5)).mul ha).mul (hk1.pow 3)).mul hk3).mul hk4))).add
    (((((((((num57 O 4384).mul (hq.pow 9)).mul (hj.pow 2)).mul ha).mul (hk1.pow 3)).mul hk3).mul hk4).add
    ((((((num57 O 3840).mul (hq.pow 9)).mul hb).mul (hk1.pow 3)).mul hk3).mul hk4)).add
    (((((((num57 O 1632).mul (hq.pow 7)).mul hl).mul (hk1.pow 3)).mul hk3).mul hk4).add
    ((((((((num57 O 5920).mul (hq.pow 4)).mul ha).mul (hk1.pow 5)).mul hk5).mul hz).neg).add
    ((((((((num57 O 2656).mul (hq.pow 8)).mul (hj.pow 2)).mul ha).mul (hk1.pow 5)).mul hk5).mul hz).neg))))).add
    ((((((((((num57 O 2304).mul (hq.pow 8)).mul hb).mul (hk1.pow 5)).mul hk5).mul hz).neg).add
    (((((((num57 O 1440).mul (hq.pow 6)).mul hl).mul (hk1.pow 5)).mul hk5).mul hz).neg)).add
    (((((((num57 O 4128).mul (hq.pow 5)).mul ha).mul (hk1.pow 3)).mul hk2).mul hk5).add
    (((((((num57 O 3552).mul (hq.pow 9)).mul (hj.pow 2)).mul ha).mul (hk1.pow 3)).mul hk2).mul hk5))).add
    ((((((((num57 O 3072).mul (hq.pow 9)).mul hb).mul (hk1.pow 3)).mul hk2).mul hk5).add
    ((((((num57 O 1440).mul (hq.pow 7)).mul hl).mul (hk1.pow 3)).mul hk2).mul hk5)).add
    ((((((num57 O 352).mul (hq.pow 5)).mul ha).mul (hk1.pow 4)).mul hk6).add
    (((((((num57 O 224).mul (hq.pow 9)).mul (hj.pow 2)).mul ha).mul (hk1.pow 4)).mul hk6).add
    (((((num57 O 192).mul (hq.pow 9)).mul hb).mul (hk1.pow 4)).mul hk6)))))) using 1 <;> ring

noncomputable def raw_block1_4 {F : Type} [Field F] (q j a b l k1 k2 k3 k4 k5 k6 j2 : F) : F :=
  ((((96*q^7*l*k1^4*k6+
    ((↑(69:ℕ):F)*(↑(1024:ℕ):F)+(↑(928:ℕ):F))*q^6*j*a*k1^8*j2)+
    ((-(((↑(376:ℕ):F)*(↑(1024:ℕ):F)+(↑(736:ℕ):F))*q^7*j*a*k1^6*k2*j2))+
    ((↑(580:ℕ):F)*(↑(1024:ℕ):F)+(↑(352:ℕ):F))*q^8*j*a*k1^4*k2^2*j2))+
    (((-(((↑(247:ℕ):F)*(↑(1024:ℕ):F)+(↑(160:ℕ):F))*q^9*j*a*k1^2*k2^3*j2))+
    3744*q^10*j*a*k2^4*j2)+
    (((↑(98:ℕ):F)*(↑(1024:ℕ):F)+(↑(288:ℕ):F))*q^8*j*a*k1^5*k3*j2+
    ((-(((↑(228:ℕ):F)*(↑(1024:ℕ):F)+(↑(896:ℕ):F))*q^9*j*a*k1^3*k2*k3*j2))+
    ((↑(43:ℕ):F)*(↑(1024:ℕ):F)+(↑(608:ℕ):F))*q^10*j*a*k1*k2^2*k3*j2))))+
    (((((↑(11:ℕ):F)*(↑(1024:ℕ):F)+(↑(64:ℕ):F))*q^10*j*a*k1^2*k3^2*j2+
    (-(((↑(17:ℕ):F)*(↑(1024:ℕ):F)+(↑(864:ℕ):F))*q^9*j*a*k1^4*k4*j2)))+
    (((↑(22:ℕ):F)*(↑(1024:ℕ):F)+(↑(256:ℕ):F))*q^10*j*a*k1^2*k2*k4*j2+
    2560*q^10*j*a*k1^3*k5*j2))+
    (((-(((↑(15:ℕ):F)*(↑(1024:ℕ):F)+(↑(288:ℕ):F))*q^8*a*k1^6*j2^2))+
    3904*q^12*j^2*a*k1^6*j2^2)+
    (2784*q^12*b*k1^6*j2^2+
    ((-(1152*q^10*l*k1^6*j2^2))+
    ((↑(49:ℕ):F)*(↑(1024:ℕ):F)+(↑(480:ℕ):F))*q^9*a*k1^4*k2*j2^2)))))

theorem read_block1_4 : read55 h r block1_4 = raw_block1_4 (k h) (j h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[3] (k h)) (δ^[4] (k h)) (δ^[5] (k h)) (δ^[6] (k h)) (δ^[2] (j h)) := rfl

theorem rate_block1_4 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 k3 k4 k5 k6 j2 ε z : F}
    {ra rb rl rk3 rk4 rk5 rk6 rj2 rz : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hk2 : Reduces O (ε^2*z*k2) 0)
    (hk3 : Reduces O (ε^3*z^2*k3) rk3)
    (hk4 : Reduces O (ε^4*z^3*k4) rk4)
    (hk5 : Reduces O (ε^5*z^4*k5) rk5)
    (hk6 : Reduces O (ε^6*z^5*k6) rk6)
    (hj2 : Reduces O (ε^2*z*j2) rj2)
    (hz : Reduces O z rz) :
    Reduces O (ε^10 * z^5 * raw_block1_4 q j a b l k1 k2 k3 k4 k5 k6 j2)
      (96*rl*rk6+(-(15648*ra*rj2^2*rz^3))+2784*rb*rj2^2*rz^3+(-(1152*rl*rj2^2*rz^3))) := by
  unfold raw_block1_4
  convert (((((((((num57 O 96).mul (hq.pow 7)).mul hl).mul (hk1.pow 4)).mul hk6).add
    (((((((num57 O 71584).mul (hq.pow 6)).mul hj).mul ha).mul (hk1.pow 8)).mul hj2).mul (hz.pow 4))).add
    ((((((((((num57 O 385760).mul (hq.pow 7)).mul hj).mul ha).mul (hk1.pow 6)).mul hk2).mul hj2).mul (hz.pow 3)).neg).add
    ((((((((num57 O 594272).mul (hq.pow 8)).mul hj).mul ha).mul (hk1.pow 4)).mul (hk2.pow 2)).mul hj2).mul (hz.pow 2)))).add
    (((((((((((num57 O 253088).mul (hq.pow 9)).mul hj).mul ha).mul (hk1.pow 2)).mul (hk2.pow 3)).mul hj2).mul hz).neg).add
    ((((((num57 O 3744).mul (hq.pow 10)).mul hj).mul ha).mul (hk2.pow 4)).mul hj2)).add
    (((((((((num57 O 100640).mul (hq.pow 8)).mul hj).mul ha).mul (hk1.pow 5)).mul hk3).mul hj2).mul (hz.pow 2)).add
    (((((((((((num57 O 234368).mul (hq.pow 9)).mul hj).mul ha).mul (hk1.pow 3)).mul hk2).mul hk3).mul hj2).mul hz).neg).add
    ((((((((num57 O 44640).mul (hq.pow 10)).mul hj).mul ha).mul hk1).mul (hk2.pow 2)).mul hk3).mul hj2))))).add
    ((((((((((num57 O 11328).mul (hq.pow 10)).mul hj).mul ha).mul (hk1.pow 2)).mul (hk3.pow 2)).mul hj2).add
    (((((((((num57 O 18272).mul (hq.pow 9)).mul hj).mul ha).mul (hk1.pow 4)).mul hk4).mul hj2).mul hz).neg)).add
    (((((((((num57 O 22784).mul (hq.pow 10)).mul hj).mul ha).mul (hk1.pow 2)).mul hk2).mul hk4).mul hj2).add
    (((((((num57 O 2560).mul (hq.pow 10)).mul hj).mul ha).mul (hk1.pow 3)).mul hk5).mul hj2))).add
    (((((((((num57 O 15648).mul (hq.pow 8)).mul ha).mul (hk1.pow 6)).mul (hj2.pow 2)).mul (hz.pow 3)).neg).add
    (((((((num57 O 3904).mul (hq.pow 12)).mul (hj.pow 2)).mul ha).mul (hk1.pow 6)).mul (hj2.pow 2)).mul (hz.pow 3))).add
    (((((((num57 O 2784).mul (hq.pow 12)).mul hb).mul (hk1.pow 6)).mul (hj2.pow 2)).mul (hz.pow 3)).add
    ((((((((num57 O 1152).mul (hq.pow 10)).mul hl).mul (hk1.pow 6)).mul (hj2.pow 2)).mul (hz.pow 3)).neg).add
    (((((((num57 O 50656).mul (hq.pow 9)).mul ha).mul (hk1.pow 4)).mul hk2).mul (hj2.pow 2)).mul (hz.pow 2))))))) using 1 <;> ring

noncomputable def raw_block1_5 {F : Type} [Field F] (q j a b l k1 k2 k3 j2 : F) : F :=
  ((((((↑(64:ℕ):F)*(↑(1024:ℕ):F)+(↑(400:ℕ):F))*q^13*j^2*a*k1^4*k2*j2^2+
    ((↑(55:ℕ):F)*(↑(1024:ℕ):F)+(↑(224:ℕ):F))*q^13*b*k1^4*k2*j2^2)+
    (((↑(20:ℕ):F)*(↑(1024:ℕ):F)+(↑(496:ℕ):F))*q^11*l*k1^4*k2*j2^2+
    ((↑(57:ℕ):F)*(↑(1024:ℕ):F)+(↑(784:ℕ):F))*q^10*a*k1^2*k2^2*j2^2))+
    ((((↑(15:ℕ):F)*(↑(1024:ℕ):F)+(↑(80:ℕ):F))*q^14*j^2*a*k1^2*k2^2*j2^2+
    ((↑(13:ℕ):F)*(↑(1024:ℕ):F)+(↑(176:ℕ):F))*q^14*b*k1^2*k2^2*j2^2)+
    (((↑(5:ℕ):F)*(↑(1024:ℕ):F)+(↑(736:ℕ):F))*q^12*l*k1^2*k2^2*j2^2+
    ((-(1296*q^11*a*k2^3*j2^2))+
    576*q^15*j^2*a*k2^3*j2^2))))+
    (((576*q^15*b*k2^3*j2^2+
    ((↑(10:ℕ):F)*(↑(1024:ℕ):F)+(↑(592:ℕ):F))*q^10*a*k1^3*k3*j2^2)+
    (3184*q^14*j^2*a*k1^3*k3*j2^2+
    2784*q^14*b*k1^3*k3*j2^2))+
    ((1200*q^12*l*k1^3*k3*j2^2+
    (-(2136*q^11*a*k1*k2*k3*j2^2)))+
    (1968*q^15*j^2*a*k1*k2*k3*j2^2+
    (1824*q^15*b*k1*k2*k3*j2^2+
    432*q^13*l*k1*k2*k3*j2^2)))))

theorem read_block1_5 : read55 h r block1_5 = raw_block1_5 (k h) (j h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[3] (k h)) (δ^[2] (j h)) := rfl

theorem rate_block1_5 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 k3 j2 ε z : F}
    {ra rb rl rk3 rj2 rz : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hk2 : Reduces O (ε^2*z*k2) 0)
    (hk3 : Reduces O (ε^3*z^2*k3) rk3)
    (hj2 : Reduces O (ε^2*z*j2) rj2)
    (hz : Reduces O z rz) :
    Reduces O (ε^10 * z^5 * raw_block1_5 q j a b l k1 k2 k3 j2)
      (10832*ra*rk3*rj2^2*rz+2784*rb*rk3*rj2^2*rz+1200*rl*rk3*rj2^2*rz) := by
  unfold raw_block1_5
  convert ((((((((((((num57 O 65936).mul (hq.pow 13)).mul (hj.pow 2)).mul ha).mul (hk1.pow 4)).mul hk2).mul (hj2.pow 2)).mul (hz.pow 2)).add
    (((((((num57 O 56544).mul (hq.pow 13)).mul hb).mul (hk1.pow 4)).mul hk2).mul (hj2.pow 2)).mul (hz.pow 2))).add
    ((((((((num57 O 20976).mul (hq.pow 11)).mul hl).mul (hk1.pow 4)).mul hk2).mul (hj2.pow 2)).mul (hz.pow 2)).add
    (((((((num57 O 59152).mul (hq.pow 10)).mul ha).mul (hk1.pow 2)).mul (hk2.pow 2)).mul (hj2.pow 2)).mul hz))).add
    ((((((((((num57 O 15440).mul (hq.pow 14)).mul (hj.pow 2)).mul ha).mul (hk1.pow 2)).mul (hk2.pow 2)).mul (hj2.pow 2)).mul hz).add
    (((((((num57 O 13488).mul (hq.pow 14)).mul hb).mul (hk1.pow 2)).mul (hk2.pow 2)).mul (hj2.pow 2)).mul hz)).add
    ((((((((num57 O 5856).mul (hq.pow 12)).mul hl).mul (hk1.pow 2)).mul (hk2.pow 2)).mul (hj2.pow 2)).mul hz).add
    (((((((num57 O 1296).mul (hq.pow 11)).mul ha).mul (hk2.pow 3)).mul (hj2.pow 2)).neg).add
    ((((((num57 O 576).mul (hq.pow 15)).mul (hj.pow 2)).mul ha).mul (hk2.pow 3)).mul (hj2.pow 2)))))).add
    ((((((((num57 O 576).mul (hq.pow 15)).mul hb).mul (hk2.pow 3)).mul (hj2.pow 2)).add
    (((((((num57 O 10832).mul (hq.pow 10)).mul ha).mul (hk1.pow 3)).mul hk3).mul (hj2.pow 2)).mul hz)).add
    (((((((((num57 O 3184).mul (hq.pow 14)).mul (hj.pow 2)).mul ha).mul (hk1.pow 3)).mul hk3).mul (hj2.pow 2)).mul hz).add
    (((((((num57 O 2784).mul (hq.pow 14)).mul hb).mul (hk1.pow 3)).mul hk3).mul (hj2.pow 2)).mul hz))).add
    (((((((((num57 O 1200).mul (hq.pow 12)).mul hl).mul (hk1.pow 3)).mul hk3).mul (hj2.pow 2)).mul hz).add
    ((((((((num57 O 2136).mul (hq.pow 11)).mul ha).mul hk1).mul hk2).mul hk3).mul (hj2.pow 2)).neg)).add
    (((((((((num57 O 1968).mul (hq.pow 15)).mul (hj.pow 2)).mul ha).mul hk1).mul hk2).mul hk3).mul (hj2.pow 2)).add
    ((((((((num57 O 1824).mul (hq.pow 15)).mul hb).mul hk1).mul hk2).mul hk3).mul (hj2.pow 2)).add
    (((((((num57 O 432).mul (hq.pow 13)).mul hl).mul hk1).mul hk2).mul hk3).mul (hj2.pow 2))))))) using 1 <;> ring

noncomputable def raw_block1_6 {F : Type} [Field F] (q j a b l k1 k2 k3 k4 j2 j3 : F) : F :=
  (((((-(312*q^11*a*k1^2*k4*j2^2))+
    384*q^15*j^2*a*k1^2*k4*j2^2)+
    (336*q^15*b*k1^2*k4*j2^2+
    144*q^13*l*k1^2*k4*j2^2))+
    ((((↑(58:ℕ):F)*(↑(1024:ℕ):F)+(↑(192:ℕ):F))*q^14*j*a*k1^4*j2^3+
    ((↑(40:ℕ):F)*(↑(1024:ℕ):F)+(↑(152:ℕ):F))*q^15*j*a*k1^2*k2*j2^3)+
    (1872*q^16*j*a*k2^2*j2^3+
    (1944*q^16*j*a*k1*k3*j2^3+
    2424*q^16*a*k1^2*j2^4))))+
    (((768*q^20*j^2*a*k1^2*j2^4+
    648*q^20*b*k1^2*j2^4)+
    (360*q^18*l*k1^2*j2^4+
    (-(324*q^17*a*k2*j2^4))))+
    ((72*q^21*j^2*a*k2*j2^4+
    72*q^21*b*k2*j2^4)+
    (234*q^22*j*a*j2^5+
    ((-(((↑(22:ℕ):F)*(↑(1024:ℕ):F)+(↑(384:ℕ):F))*q^7*j*a*k1^7*j3))+
    ((↑(84:ℕ):F)*(↑(1024:ℕ):F)+(↑(976:ℕ):F))*q^8*j*a*k1^5*k2*j3)))))

theorem read_block1_6 : read55 h r block1_6 = raw_block1_6 (k h) (j h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[3] (k h)) (δ^[4] (k h)) (δ^[2] (j h)) (δ^[3] (j h)) := rfl

theorem rate_block1_6 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 k3 k4 j2 j3 ε z : F}
    {ra rb rl rk3 rk4 rj2 rj3 rz : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hk2 : Reduces O (ε^2*z*k2) 0)
    (hk3 : Reduces O (ε^3*z^2*k3) rk3)
    (hk4 : Reduces O (ε^4*z^3*k4) rk4)
    (hj2 : Reduces O (ε^2*z*j2) rj2)
    (hj3 : Reduces O (ε^3*z^2*j3) rj3)
    (hz : Reduces O z rz) :
    Reduces O (ε^10 * z^5 * raw_block1_6 q j a b l k1 k2 k3 k4 j2 j3)
      ((-(312*ra*rk4*rj2^2))+336*rb*rk4*rj2^2+144*rl*rk4*rj2^2+2424*ra*rj2^4*rz+648*rb*rj2^4*rz+360*rl*rj2^4*rz) := by
  unfold raw_block1_6
  convert (((((((((((num57 O 312).mul (hq.pow 11)).mul ha).mul (hk1.pow 2)).mul hk4).mul (hj2.pow 2)).neg).add
    (((((((num57 O 384).mul (hq.pow 15)).mul (hj.pow 2)).mul ha).mul (hk1.pow 2)).mul hk4).mul (hj2.pow 2))).add
    (((((((num57 O 336).mul (hq.pow 15)).mul hb).mul (hk1.pow 2)).mul hk4).mul (hj2.pow 2)).add
    ((((((num57 O 144).mul (hq.pow 13)).mul hl).mul (hk1.pow 2)).mul hk4).mul (hj2.pow 2)))).add
    (((((((((num57 O 59584).mul (hq.pow 14)).mul hj).mul ha).mul (hk1.pow 4)).mul (hj2.pow 3)).mul (hz.pow 2)).add
    ((((((((num57 O 41112).mul (hq.pow 15)).mul hj).mul ha).mul (hk1.pow 2)).mul hk2).mul (hj2.pow 3)).mul hz)).add
    (((((((num57 O 1872).mul (hq.pow 16)).mul hj).mul ha).mul (hk2.pow 2)).mul (hj2.pow 3)).add
    ((((((((num57 O 1944).mul (hq.pow 16)).mul hj).mul ha).mul hk1).mul hk3).mul (hj2.pow 3)).add
    ((((((num57 O 2424).mul (hq.pow 16)).mul ha).mul (hk1.pow 2)).mul (hj2.pow 4)).mul hz))))).add
    ((((((((((num57 O 768).mul (hq.pow 20)).mul (hj.pow 2)).mul ha).mul (hk1.pow 2)).mul (hj2.pow 4)).mul hz).add
    ((((((num57 O 648).mul (hq.pow 20)).mul hb).mul (hk1.pow 2)).mul (hj2.pow 4)).mul hz)).add
    (((((((num57 O 360).mul (hq.pow 18)).mul hl).mul (hk1.pow 2)).mul (hj2.pow 4)).mul hz).add
    ((((((num57 O 324).mul (hq.pow 17)).mul ha).mul hk2).mul (hj2.pow 4)).neg))).add
    ((((((((num57 O 72).mul (hq.pow 21)).mul (hj.pow 2)).mul ha).mul hk2).mul (hj2.pow 4)).add
    (((((num57 O 72).mul (hq.pow 21)).mul hb).mul hk2).mul (hj2.pow 4))).add
    ((((((num57 O 234).mul (hq.pow 22)).mul hj).mul ha).mul (hj2.pow 5)).add
    (((((((((num57 O 22912).mul (hq.pow 7)).mul hj).mul ha).mul (hk1.pow 7)).mul hj3).mul (hz.pow 3)).neg).add
    ((((((((num57 O 86992).mul (hq.pow 8)).mul hj).mul ha).mul (hk1.pow 5)).mul hk2).mul hj3).mul (hz.pow 2))))))) using 1 <;> ring

noncomputable def raw_block1_7 {F : Type} [Field F] (q j a b l k1 k2 k3 k4 j2 j3 : F) : F :=
  (((((-(((↑(84:ℕ):F)*(↑(1024:ℕ):F)+(↑(272:ℕ):F))*q^9*j*a*k1^3*k2^2*j3))+
    ((↑(4:ℕ):F)*(↑(1024:ℕ):F)+(↑(224:ℕ):F))*q^10*j*a*k1*k2^3*j3)+
    ((-(((↑(19:ℕ):F)*(↑(1024:ℕ):F)+(↑(560:ℕ):F))*q^9*j*a*k1^4*k3*j3))+
    ((↑(10:ℕ):F)*(↑(1024:ℕ):F)+(↑(848:ℕ):F))*q^10*j*a*k1^2*k2*k3*j3))+
    ((2240*q^10*j*a*k1^3*k4*j3+
    ((↑(11:ℕ):F)*(↑(1024:ℕ):F)+(↑(832:ℕ):F))*q^9*a*k1^5*j2*j3)+
    (((↑(18:ℕ):F)*(↑(1024:ℕ):F)+(↑(48:ℕ):F))*q^13*j^2*a*k1^5*j2*j3+
    (((↑(15:ℕ):F)*(↑(1024:ℕ):F)+(↑(192:ℕ):F))*q^13*b*k1^5*j2*j3+
    ((↑(4:ℕ):F)*(↑(1024:ℕ):F)+(↑(800:ℕ):F))*q^11*l*k1^5*j2*j3))))+
    (((((↑(61:ℕ):F)*(↑(1024:ℕ):F)+(↑(800:ℕ):F))*q^10*a*k1^3*k2*j2*j3+
    ((↑(30:ℕ):F)*(↑(1024:ℕ):F)+(↑(936:ℕ):F))*q^14*j^2*a*k1^3*k2*j2*j3)+
    (((↑(26:ℕ):F)*(↑(1024:ℕ):F)+(↑(592:ℕ):F))*q^14*b*k1^3*k2*j2*j3+
    ((↑(11:ℕ):F)*(↑(1024:ℕ):F)+(↑(472:ℕ):F))*q^12*l*k1^3*k2*j2*j3))+
    ((2808*q^11*a*k1*k2^2*j2*j3+
    3504*q^15*j^2*a*k1*k2^2*j2*j3)+
    (3168*q^15*b*k1*k2^2*j2*j3+
    (1008*q^13*l*k1*k2^2*j2*j3+
    24*q^11*a*k1^2*k3*j2*j3)))))

theorem read_block1_7 : read55 h r block1_7 = raw_block1_7 (k h) (j h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[3] (k h)) (δ^[4] (k h)) (δ^[2] (j h)) (δ^[3] (j h)) := rfl

theorem rate_block1_7 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 k3 k4 j2 j3 ε z : F}
    {ra rb rl rk3 rk4 rj2 rj3 rz : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hk2 : Reduces O (ε^2*z*k2) 0)
    (hk3 : Reduces O (ε^3*z^2*k3) rk3)
    (hk4 : Reduces O (ε^4*z^3*k4) rk4)
    (hj2 : Reduces O (ε^2*z*j2) rj2)
    (hj3 : Reduces O (ε^3*z^2*j3) rj3)
    (hz : Reduces O z rz) :
    Reduces O (ε^10 * z^5 * raw_block1_7 q j a b l k1 k2 k3 k4 j2 j3)
      (12096*ra*rj2*rj3*rz^2+15552*rb*rj2*rj3*rz^2+4896*rl*rj2*rj3*rz^2+24*ra*rk3*rj2*rj3) := by
  unfold raw_block1_7
  convert (((((((((((((num57 O 86288).mul (hq.pow 9)).mul hj).mul ha).mul (hk1.pow 3)).mul (hk2.pow 2)).mul hj3).mul hz).neg).add
    (((((((num57 O 4320).mul (hq.pow 10)).mul hj).mul ha).mul hk1).mul (hk2.pow 3)).mul hj3)).add
    ((((((((((num57 O 20016).mul (hq.pow 9)).mul hj).mul ha).mul (hk1.pow 4)).mul hk3).mul hj3).mul hz).neg).add
    ((((((((num57 O 11088).mul (hq.pow 10)).mul hj).mul ha).mul (hk1.pow 2)).mul hk2).mul hk3).mul hj3))).add
    (((((((((num57 O 2240).mul (hq.pow 10)).mul hj).mul ha).mul (hk1.pow 3)).mul hk4).mul hj3).add
    (((((((num57 O 12096).mul (hq.pow 9)).mul ha).mul (hk1.pow 5)).mul hj2).mul hj3).mul (hz.pow 2))).add
    (((((((((num57 O 18480).mul (hq.pow 13)).mul (hj.pow 2)).mul ha).mul (hk1.pow 5)).mul hj2).mul hj3).mul (hz.pow 2)).add
    ((((((((num57 O 15552).mul (hq.pow 13)).mul hb).mul (hk1.pow 5)).mul hj2).mul hj3).mul (hz.pow 2)).add
    (((((((num57 O 4896).mul (hq.pow 11)).mul hl).mul (hk1.pow 5)).mul hj2).mul hj3).mul (hz.pow 2)))))).add
    (((((((((((num57 O 63264).mul (hq.pow 10)).mul ha).mul (hk1.pow 3)).mul hk2).mul hj2).mul hj3).mul hz).add
    (((((((((num57 O 31656).mul (hq.pow 14)).mul (hj.pow 2)).mul ha).mul (hk1.pow 3)).mul hk2).mul hj2).mul hj3).mul hz)).add
    (((((((((num57 O 27216).mul (hq.pow 14)).mul hb).mul (hk1.pow 3)).mul hk2).mul hj2).mul hj3).mul hz).add
    ((((((((num57 O 11736).mul (hq.pow 12)).mul hl).mul (hk1.pow 3)).mul hk2).mul hj2).mul hj3).mul hz))).add
    (((((((((num57 O 2808).mul (hq.pow 11)).mul ha).mul hk1).mul (hk2.pow 2)).mul hj2).mul hj3).add
    ((((((((num57 O 3504).mul (hq.pow 15)).mul (hj.pow 2)).mul ha).mul hk1).mul (hk2.pow 2)).mul hj2).mul hj3)).add
    ((((((((num57 O 3168).mul (hq.pow 15)).mul hb).mul hk1).mul (hk2.pow 2)).mul hj2).mul hj3).add
    ((((((((num57 O 1008).mul (hq.pow 13)).mul hl).mul hk1).mul (hk2.pow 2)).mul hj2).mul hj3).add
    (((((((num57 O 24).mul (hq.pow 11)).mul ha).mul (hk1.pow 2)).mul hk3).mul hj2).mul hj3)))))) using 1 <;> ring

noncomputable def raw_block1_8 {F : Type} [Field F] (q j a b l k1 k2 k3 j2 j3 : F) : F :=
  ((((1464*q^15*j^2*a*k1^2*k3*j2*j3+
    1296*q^15*b*k1^2*k3*j2*j3)+
    (504*q^13*l*k1^2*k3*j2*j3+
    ((↑(37:ℕ):F)*(↑(1024:ℕ):F)+(↑(208:ℕ):F))*q^15*j*a*k1^3*j2^2*j3))+
    ((((↑(10:ℕ):F)*(↑(1024:ℕ):F)+(↑(56:ℕ):F))*q^16*j*a*k1*k2*j2^2*j3+
    492*q^17*a*k1*j2^3*j3)+
    (252*q^21*j^2*a*k1*j2^3*j3+
    (216*q^21*b*k1*j2^3*j3+
    108*q^19*l*k1*j2^3*j3))))+
    (((((↑(6:ℕ):F)*(↑(1024:ℕ):F)+(↑(336:ℕ):F))*q^10*a*k1^4*j3^2+
    3216*q^14*j^2*a*k1^4*j3^2)+
    (2736*q^14*b*k1^4*j3^2+
    1152*q^12*l*k1^4*j3^2))+
    ((1872*q^11*a*k1^2*k2*j3^2+
    1824*q^15*j^2*a*k1^2*k2*j3^2)+
    (1584*q^15*b*k1^2*k2*j3^2+
    (720*q^13*l*k1^2*k2*j3^2+
    3420*q^16*j*a*k1^2*j2*j3^2)))))

theorem read_block1_8 : read55 h r block1_8 = raw_block1_8 (k h) (j h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[3] (k h)) (δ^[2] (j h)) (δ^[3] (j h)) := rfl

theorem rate_block1_8 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 k3 j2 j3 ε z : F}
    {ra rb rl rk3 rj2 rj3 rz : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hk2 : Reduces O (ε^2*z*k2) 0)
    (hk3 : Reduces O (ε^3*z^2*k3) rk3)
    (hj2 : Reduces O (ε^2*z*j2) rj2)
    (hj3 : Reduces O (ε^3*z^2*j3) rj3)
    (hz : Reduces O z rz) :
    Reduces O (ε^10 * z^5 * raw_block1_8 q j a b l k1 k2 k3 j2 j3)
      (1296*rb*rk3*rj2*rj3+504*rl*rk3*rj2*rj3+492*ra*rj2^3*rj3+216*rb*rj2^3*rj3+108*rl*rj2^3*rj3+6480*ra*rj3^2*rz+2736*rb*rj3^2*rz+1152*rl*rj3^2*rz) := by
  unfold raw_block1_8
  convert ((((((((((((num57 O 1464).mul (hq.pow 15)).mul (hj.pow 2)).mul ha).mul (hk1.pow 2)).mul hk3).mul hj2).mul hj3).add
    (((((((num57 O 1296).mul (hq.pow 15)).mul hb).mul (hk1.pow 2)).mul hk3).mul hj2).mul hj3)).add
    ((((((((num57 O 504).mul (hq.pow 13)).mul hl).mul (hk1.pow 2)).mul hk3).mul hj2).mul hj3).add
    ((((((((num57 O 38096).mul (hq.pow 15)).mul hj).mul ha).mul (hk1.pow 3)).mul (hj2.pow 2)).mul hj3).mul hz))).add
    ((((((((((num57 O 10296).mul (hq.pow 16)).mul hj).mul ha).mul hk1).mul hk2).mul (hj2.pow 2)).mul hj3).add
    ((((((num57 O 492).mul (hq.pow 17)).mul ha).mul hk1).mul (hj2.pow 3)).mul hj3)).add
    ((((((((num57 O 252).mul (hq.pow 21)).mul (hj.pow 2)).mul ha).mul hk1).mul (hj2.pow 3)).mul hj3).add
    (((((((num57 O 216).mul (hq.pow 21)).mul hb).mul hk1).mul (hj2.pow 3)).mul hj3).add
    ((((((num57 O 108).mul (hq.pow 19)).mul hl).mul hk1).mul (hj2.pow 3)).mul hj3))))).add
    (((((((((num57 O 6480).mul (hq.pow 10)).mul ha).mul (hk1.pow 4)).mul (hj3.pow 2)).mul hz).add
    (((((((num57 O 3216).mul (hq.pow 14)).mul (hj.pow 2)).mul ha).mul (hk1.pow 4)).mul (hj3.pow 2)).mul hz)).add
    (((((((num57 O 2736).mul (hq.pow 14)).mul hb).mul (hk1.pow 4)).mul (hj3.pow 2)).mul hz).add
    ((((((num57 O 1152).mul (hq.pow 12)).mul hl).mul (hk1.pow 4)).mul (hj3.pow 2)).mul hz))).add
    ((((((((num57 O 1872).mul (hq.pow 11)).mul ha).mul (hk1.pow 2)).mul hk2).mul (hj3.pow 2)).add
    (((((((num57 O 1824).mul (hq.pow 15)).mul (hj.pow 2)).mul ha).mul (hk1.pow 2)).mul hk2).mul (hj3.pow 2))).add
    (((((((num57 O 1584).mul (hq.pow 15)).mul hb).mul (hk1.pow 2)).mul hk2).mul (hj3.pow 2)).add
    (((((((num57 O 720).mul (hq.pow 13)).mul hl).mul (hk1.pow 2)).mul hk2).mul (hj3.pow 2)).add
    (((((((num57 O 3420).mul (hq.pow 16)).mul hj).mul ha).mul (hk1.pow 2)).mul hj2).mul (hj3.pow 2))))))) using 1 <;> ring

noncomputable def raw_block1_9 {F : Type} [Field F] (q j a b l k1 k2 k3 j2 j3 j4 j5 : F) : F :=
  ((((3504*q^8*j*a*k1^6*j4+
    (-(((↑(9:ℕ):F)*(↑(1024:ℕ):F)+(↑(576:ℕ):F))*q^9*j*a*k1^4*k2*j4)))+
    ((-(1008*q^10*j*a*k1^2*k2^2*j4))+
    192*q^10*j*a*k1^3*k3*j4))+
    ((((↑(8:ℕ):F)*(↑(1024:ℕ):F)+(↑(976:ℕ):F))*q^10*a*k1^4*j2*j4+
    ((↑(4:ℕ):F)*(↑(1024:ℕ):F)+(↑(192:ℕ):F))*q^14*j^2*a*k1^4*j2*j4)+
    (3648*q^14*b*k1^4*j2*j4+
    (1536*q^12*l*k1^4*j2*j4+
    ((↑(5:ℕ):F)*(↑(1024:ℕ):F)+(↑(152:ℕ):F))*q^11*a*k1^2*k2*j2*j4))))+
    (((2432*q^15*j^2*a*k1^2*k2*j2*j4+
    2112*q^15*b*k1^2*k2*j2*j4)+
    (960*q^13*l*k1^2*k2*j2*j4+
    2500*q^16*j*a*k1^2*j2^2*j4))+
    ((1288*q^11*a*k1^3*j3*j4+
    560*q^15*j^2*a*k1^3*j3*j4)+
    (480*q^15*b*k1^3*j3*j4+
    (240*q^13*l*k1^3*j3*j4+
    (-(336*q^9*j*a*k1^5*j5)))))))

theorem read_block1_9 : read55 h r block1_9 = raw_block1_9 (k h) (j h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[3] (k h)) (δ^[2] (j h)) (δ^[3] (j h)) (δ^[4] (j h)) (δ^[5] (j h)) := rfl

theorem rate_block1_9 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 k3 j2 j3 j4 j5 ε z : F}
    {ra rb rl rk3 rj2 rj3 rj4 rj5 rz : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hk2 : Reduces O (ε^2*z*k2) 0)
    (hk3 : Reduces O (ε^3*z^2*k3) rk3)
    (hj2 : Reduces O (ε^2*z*j2) rj2)
    (hj3 : Reduces O (ε^3*z^2*j3) rj3)
    (hj4 : Reduces O (ε^4*z^3*j4) rj4)
    (hj5 : Reduces O (ε^5*z^4*j5) rj5)
    (hz : Reduces O z rz) :
    Reduces O (ε^10 * z^5 * raw_block1_9 q j a b l k1 k2 k3 j2 j3 j4 j5)
      (9168*ra*rj2*rj4*rz+3648*rb*rj2*rj4*rz+1536*rl*rj2*rj4*rz+1288*ra*rj3*rj4+480*rb*rj3*rj4+240*rl*rj3*rj4) := by
  unfold raw_block1_9
  convert (((((((((((num57 O 3504).mul (hq.pow 8)).mul hj).mul ha).mul (hk1.pow 6)).mul hj4).mul (hz.pow 2)).add
    (((((((((num57 O 9792).mul (hq.pow 9)).mul hj).mul ha).mul (hk1.pow 4)).mul hk2).mul hj4).mul hz).neg)).add
    (((((((((num57 O 1008).mul (hq.pow 10)).mul hj).mul ha).mul (hk1.pow 2)).mul (hk2.pow 2)).mul hj4).neg).add
    (((((((num57 O 192).mul (hq.pow 10)).mul hj).mul ha).mul (hk1.pow 3)).mul hk3).mul hj4))).add
    (((((((((num57 O 9168).mul (hq.pow 10)).mul ha).mul (hk1.pow 4)).mul hj2).mul hj4).mul hz).add
    ((((((((num57 O 4288).mul (hq.pow 14)).mul (hj.pow 2)).mul ha).mul (hk1.pow 4)).mul hj2).mul hj4).mul hz)).add
    ((((((((num57 O 3648).mul (hq.pow 14)).mul hb).mul (hk1.pow 4)).mul hj2).mul hj4).mul hz).add
    ((((((((num57 O 1536).mul (hq.pow 12)).mul hl).mul (hk1.pow 4)).mul hj2).mul hj4).mul hz).add
    (((((((num57 O 5272).mul (hq.pow 11)).mul ha).mul (hk1.pow 2)).mul hk2).mul hj2).mul hj4))))).add
    (((((((((((num57 O 2432).mul (hq.pow 15)).mul (hj.pow 2)).mul ha).mul (hk1.pow 2)).mul hk2).mul hj2).mul hj4).add
    (((((((num57 O 2112).mul (hq.pow 15)).mul hb).mul (hk1.pow 2)).mul hk2).mul hj2).mul hj4)).add
    ((((((((num57 O 960).mul (hq.pow 13)).mul hl).mul (hk1.pow 2)).mul hk2).mul hj2).mul hj4).add
    (((((((num57 O 2500).mul (hq.pow 16)).mul hj).mul ha).mul (hk1.pow 2)).mul (hj2.pow 2)).mul hj4))).add
    ((((((((num57 O 1288).mul (hq.pow 11)).mul ha).mul (hk1.pow 3)).mul hj3).mul hj4).add
    (((((((num57 O 560).mul (hq.pow 15)).mul (hj.pow 2)).mul ha).mul (hk1.pow 3)).mul hj3).mul hj4)).add
    (((((((num57 O 480).mul (hq.pow 15)).mul hb).mul (hk1.pow 3)).mul hj3).mul hj4).add
    (((((((num57 O 240).mul (hq.pow 13)).mul hl).mul (hk1.pow 3)).mul hj3).mul hj4).add
    ((((((((num57 O 336).mul (hq.pow 9)).mul hj).mul ha).mul (hk1.pow 5)).mul hj5).mul hz).neg)))))) using 1 <;> ring

noncomputable def raw_block1_10 {F : Type} [Field F] (q j a b l k1 k2 j2 j5 j6 : F) : F :=
  (((-(624*q^10*j*a*k1^3*k2*j5))+
    (1064*q^11*a*k1^3*j2*j5+
    280*q^15*j^2*a*k1^3*j2*j5))+
    (240*q^15*b*k1^3*j2*j5+
    (120*q^13*l*k1^3*j2*j5+
    (-(48*q^10*j*a*k1^4*j6)))))

theorem read_block1_10 : read55 h r block1_10 = raw_block1_10 (k h) (j h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[2] (j h)) (δ^[5] (j h)) (δ^[6] (j h)) := rfl

theorem rate_block1_10 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 j2 j5 j6 ε z : F}
    {ra rb rl rj2 rj5 rj6 : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hk2 : Reduces O (ε^2*z*k2) 0)
    (hj2 : Reduces O (ε^2*z*j2) rj2)
    (hj5 : Reduces O (ε^5*z^4*j5) rj5)
    (hj6 : Reduces O (ε^6*z^5*j6) rj6) :
    Reduces O (ε^10 * z^5 * raw_block1_10 q j a b l k1 k2 j2 j5 j6)
      (1064*ra*rj2*rj5+240*rb*rj2*rj5+120*rl*rj2*rj5) := by
  unfold raw_block1_10
  convert ((((((((((num57 O 624).mul (hq.pow 10)).mul hj).mul ha).mul (hk1.pow 3)).mul hk2).mul hj5).neg).add
    (((((((num57 O 1064).mul (hq.pow 11)).mul ha).mul (hk1.pow 3)).mul hj2).mul hj5).add
    (((((((num57 O 280).mul (hq.pow 15)).mul (hj.pow 2)).mul ha).mul (hk1.pow 3)).mul hj2).mul hj5))).add
    (((((((num57 O 240).mul (hq.pow 15)).mul hb).mul (hk1.pow 3)).mul hj2).mul hj5).add
    (((((((num57 O 120).mul (hq.pow 13)).mul hl).mul (hk1.pow 3)).mul hj2).mul hj5).add
    (((((((num57 O 48).mul (hq.pow 10)).mul hj).mul ha).mul (hk1.pow 4)).mul hj6).neg)))) using 1 <;> ring

end QSR.Integration.Ord.AxisField.Fast
