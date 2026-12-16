import Code63_2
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


noncomputable def raw_block2_0 {F : Type} [Field F] (q j a b l k1 k2 : F) : F :=
  ((((((↑(5625:ℕ):F)*(↑(1024:ℕ):F)+(↑(0:ℕ):F))*a*k1^11+
    ((↑(637:ℕ):F)*(↑(1024:ℕ):F)+(↑(512:ℕ):F))*q^4*j^2*a*k1^11)+
    (((↑(562:ℕ):F)*(↑(1024:ℕ):F)+(↑(512:ℕ):F))*q^4*b*k1^11+
    ((↑(630:ℕ):F)*(↑(1024:ℕ):F)+(↑(0:ℕ):F))*q^2*l*k1^11))+
    (((-(((↑(22711:ℕ):F)*(↑(1024:ℕ):F)+(↑(512:ℕ):F))*q*a*k1^9*k2))+
    (-(((↑(3966:ℕ):F)*(↑(1024:ℕ):F)+(↑(896:ℕ):F))*q^5*j^2*a*k1^9*k2)))+
    ((-(((↑(3502:ℕ):F)*(↑(1024:ℕ):F)+(↑(512:ℕ):F))*q^5*b*k1^9*k2))+
    ((-(((↑(3248:ℕ):F)*(↑(1024:ℕ):F)+(↑(448:ℕ):F))*q^3*l*k1^9*k2))+
    ((↑(30826:ℕ):F)*(↑(1024:ℕ):F)+(↑(0:ℕ):F))*q^2*a*k1^7*k2^2))))+
    (((((↑(8840:ℕ):F)*(↑(1024:ℕ):F)+(↑(640:ℕ):F))*q^6*j^2*a*k1^7*k2^2+
    ((↑(7814:ℕ):F)*(↑(1024:ℕ):F)+(↑(256:ℕ):F))*q^6*b*k1^7*k2^2)+
    (((↑(5897:ℕ):F)*(↑(1024:ℕ):F)+(↑(832:ℕ):F))*q^4*l*k1^7*k2^2+
    (-(((↑(16075:ℕ):F)*(↑(1024:ℕ):F)+(↑(960:ℕ):F))*q^3*a*k1^5*k2^3))))+
    (((-(((↑(8364:ℕ):F)*(↑(1024:ℕ):F)+(↑(384:ℕ):F))*q^7*j^2*a*k1^5*k2^3))+
    (-(((↑(7408:ℕ):F)*(↑(1024:ℕ):F)+(↑(128:ℕ):F))*q^7*b*k1^5*k2^3)))+
    ((-(((↑(4436:ℕ):F)*(↑(1024:ℕ):F)+(↑(256:ℕ):F))*q^5*l*k1^5*k2^3))+
    (((↑(2663:ℕ):F)*(↑(1024:ℕ):F)+(↑(704:ℕ):F))*q^4*a*k1^3*k2^4+
    ((↑(3008:ℕ):F)*(↑(1024:ℕ):F)+(↑(640:ℕ):F))*q^8*j^2*a*k1^3*k2^4)))))

theorem read_block2_0 : read55 h r block2_0 = raw_block2_0 (k h) (j h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (δ^[1] (k h)) (δ^[2] (k h)) := rfl

theorem rate_block2_0 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 ε z : F}
    {ra rb rl rk2 rz : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hk2 : Reduces O (ε^2*z*k2) rk2)
    (hz : Reduces O z rz) :
    Reduces O (ε^11 * z^6 * raw_block2_0 q j a b l k1 k2)
      (5760000*ra*rz^6+576000*rb*rz^6+645120*rl*rz^6+(-(23256576*ra*rk2*rz^5))+(-(3586560*rb*rk2*rz^5))+(-(3326400*rl*rk2*rz^5))+31565824*ra*rk2^2*rz^4+8001792*rb*rk2^2*rz^4+6039360*rl*rk2^2*rz^4+(-(16461760*ra*rk2^3*rz^3))+(-(7585920*rb*rk2^3*rz^3))+(-(4542720*rl*rk2^3*rz^3))+2727616*ra*rk2^4*rz^2) := by
  unfold raw_block2_0
  convert ((((((((num57 O 5760000).mul ha).mul (hk1.pow 11)).mul (hz.pow 6)).add
    ((((((num57 O 652800).mul (hq.pow 4)).mul (hj.pow 2)).mul ha).mul (hk1.pow 11)).mul (hz.pow 6))).add
    ((((((num57 O 576000).mul (hq.pow 4)).mul hb).mul (hk1.pow 11)).mul (hz.pow 6)).add
    (((((num57 O 645120).mul (hq.pow 2)).mul hl).mul (hk1.pow 11)).mul (hz.pow 6)))).add
    (((((((((num57 O 23256576).mul hq).mul ha).mul (hk1.pow 9)).mul hk2).mul (hz.pow 5)).neg).add
    ((((((((num57 O 4062080).mul (hq.pow 5)).mul (hj.pow 2)).mul ha).mul (hk1.pow 9)).mul hk2).mul (hz.pow 5)).neg)).add
    ((((((((num57 O 3586560).mul (hq.pow 5)).mul hb).mul (hk1.pow 9)).mul hk2).mul (hz.pow 5)).neg).add
    ((((((((num57 O 3326400).mul (hq.pow 3)).mul hl).mul (hk1.pow 9)).mul hk2).mul (hz.pow 5)).neg).add
    ((((((num57 O 31565824).mul (hq.pow 2)).mul ha).mul (hk1.pow 7)).mul (hk2.pow 2)).mul (hz.pow 4)))))).add
    ((((((((((num57 O 9052800).mul (hq.pow 6)).mul (hj.pow 2)).mul ha).mul (hk1.pow 7)).mul (hk2.pow 2)).mul (hz.pow 4)).add
    ((((((num57 O 8001792).mul (hq.pow 6)).mul hb).mul (hk1.pow 7)).mul (hk2.pow 2)).mul (hz.pow 4))).add
    (((((((num57 O 6039360).mul (hq.pow 4)).mul hl).mul (hk1.pow 7)).mul (hk2.pow 2)).mul (hz.pow 4)).add
    (((((((num57 O 16461760).mul (hq.pow 3)).mul ha).mul (hk1.pow 5)).mul (hk2.pow 3)).mul (hz.pow 3)).neg))).add
    ((((((((((num57 O 8565120).mul (hq.pow 7)).mul (hj.pow 2)).mul ha).mul (hk1.pow 5)).mul (hk2.pow 3)).mul (hz.pow 3)).neg).add
    (((((((num57 O 7585920).mul (hq.pow 7)).mul hb).mul (hk1.pow 5)).mul (hk2.pow 3)).mul (hz.pow 3)).neg)).add
    ((((((((num57 O 4542720).mul (hq.pow 5)).mul hl).mul (hk1.pow 5)).mul (hk2.pow 3)).mul (hz.pow 3)).neg).add
    (((((((num57 O 2727616).mul (hq.pow 4)).mul ha).mul (hk1.pow 3)).mul (hk2.pow 4)).mul (hz.pow 2)).add
    (((((((num57 O 3080832).mul (hq.pow 8)).mul (hj.pow 2)).mul ha).mul (hk1.pow 3)).mul (hk2.pow 4)).mul (hz.pow 2))))))) using 1 <;> ring

noncomputable def raw_block2_1 {F : Type} [Field F] (q j a b l k1 k2 k3 : F) : F :=
  ((((((↑(2676:ℕ):F)*(↑(1024:ℕ):F)+(↑(384:ℕ):F))*q^8*b*k1^3*k2^4+
    ((↑(1224:ℕ):F)*(↑(1024:ℕ):F)+(↑(768:ℕ):F))*q^6*l*k1^3*k2^4)+
    ((-(((↑(59:ℕ):F)*(↑(1024:ℕ):F)+(↑(832:ℕ):F))*q^5*a*k1*k2^5))+
    (-(((↑(244:ℕ):F)*(↑(1024:ℕ):F)+(↑(512:ℕ):F))*q^9*j^2*a*k1*k2^5))))+
    (((-(((↑(220:ℕ):F)*(↑(1024:ℕ):F)+(↑(512:ℕ):F))*q^9*b*k1*k2^5))+
    (-(((↑(72:ℕ):F)*(↑(1024:ℕ):F)+(↑(0:ℕ):F))*q^7*l*k1*k2^5)))+
    (((↑(4848:ℕ):F)*(↑(1024:ℕ):F)+(↑(0:ℕ):F))*q^2*a*k1^8*k3+
    (((↑(1156:ℕ):F)*(↑(1024:ℕ):F)+(↑(896:ℕ):F))*q^6*j^2*a*k1^8*k3+
    ((↑(1021:ℕ):F)*(↑(1024:ℕ):F)+(↑(512:ℕ):F))*q^6*b*k1^8*k3))))+
    (((((↑(818:ℕ):F)*(↑(1024:ℕ):F)+(↑(448:ℕ):F))*q^4*l*k1^8*k3+
    (-(((↑(10529:ℕ):F)*(↑(1024:ℕ):F)+(↑(320:ℕ):F))*q^3*a*k1^6*k2*k3)))+
    ((-(((↑(4299:ℕ):F)*(↑(1024:ℕ):F)+(↑(0:ℕ):F))*q^7*j^2*a*k1^6*k2*k3))+
    (-(((↑(3801:ℕ):F)*(↑(1024:ℕ):F)+(↑(384:ℕ):F))*q^7*b*k1^6*k2*k3))))+
    (((-(((↑(2462:ℕ):F)*(↑(1024:ℕ):F)+(↑(832:ℕ):F))*q^5*l*k1^6*k2*k3))+
    ((↑(5646:ℕ):F)*(↑(1024:ℕ):F)+(↑(128:ℕ):F))*q^4*a*k1^4*k2^2*k3)+
    (((↑(4560:ℕ):F)*(↑(1024:ℕ):F)+(↑(320:ℕ):F))*q^8*j^2*a*k1^4*k2^2*k3+
    (((↑(4045:ℕ):F)*(↑(1024:ℕ):F)+(↑(128:ℕ):F))*q^8*b*k1^4*k2^2*k3+
    ((↑(2050:ℕ):F)*(↑(1024:ℕ):F)+(↑(896:ℕ):F))*q^6*l*k1^4*k2^2*k3)))))

theorem read_block2_1 : read55 h r block2_1 = raw_block2_1 (k h) (j h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[3] (k h)) := rfl

theorem rate_block2_1 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 k3 ε z : F}
    {ra rb rl rk2 rk3 rz : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hk2 : Reduces O (ε^2*z*k2) rk2)
    (hk3 : Reduces O (ε^3*z^2*k3) rk3)
    (hz : Reduces O z rz) :
    Reduces O (ε^11 * z^6 * raw_block2_1 q j a b l k1 k2 k3)
      (2740608*rb*rk2^4*rz^2+1254144*rl*rk2^4*rz^2+(-(61248*ra*rk2^5*rz))+(-(225792*rb*rk2^5*rz))+(-(73728*rl*rk2^5*rz))+4964352*ra*rk3*rz^4+1046016*rb*rk3*rz^4+838080*rl*rk3*rz^4+(-(10782016*ra*rk2*rk3*rz^3))+(-(3892608*rb*rk2*rk3*rz^3))+(-(2521920*rl*rk2*rk3*rz^3))+5781632*ra*rk2^2*rk3*rz^2+4142208*rb*rk2^2*rk3*rz^2+2100096*rl*rk2^2*rk3*rz^2) := by
  unfold raw_block2_1
  convert ((((((((((num57 O 2740608).mul (hq.pow 8)).mul hb).mul (hk1.pow 3)).mul (hk2.pow 4)).mul (hz.pow 2)).add
    ((((((num57 O 1254144).mul (hq.pow 6)).mul hl).mul (hk1.pow 3)).mul (hk2.pow 4)).mul (hz.pow 2))).add
    ((((((((num57 O 61248).mul (hq.pow 5)).mul ha).mul hk1).mul (hk2.pow 5)).mul hz).neg).add
    ((((((((num57 O 250368).mul (hq.pow 9)).mul (hj.pow 2)).mul ha).mul hk1).mul (hk2.pow 5)).mul hz).neg))).add
    (((((((((num57 O 225792).mul (hq.pow 9)).mul hb).mul hk1).mul (hk2.pow 5)).mul hz).neg).add
    (((((((num57 O 73728).mul (hq.pow 7)).mul hl).mul hk1).mul (hk2.pow 5)).mul hz).neg)).add
    (((((((num57 O 4964352).mul (hq.pow 2)).mul ha).mul (hk1.pow 8)).mul hk3).mul (hz.pow 4)).add
    ((((((((num57 O 1184640).mul (hq.pow 6)).mul (hj.pow 2)).mul ha).mul (hk1.pow 8)).mul hk3).mul (hz.pow 4)).add
    ((((((num57 O 1046016).mul (hq.pow 6)).mul hb).mul (hk1.pow 8)).mul hk3).mul (hz.pow 4)))))).add
    (((((((((num57 O 838080).mul (hq.pow 4)).mul hl).mul (hk1.pow 8)).mul hk3).mul (hz.pow 4)).add
    ((((((((num57 O 10782016).mul (hq.pow 3)).mul ha).mul (hk1.pow 6)).mul hk2).mul hk3).mul (hz.pow 3)).neg)).add
    ((((((((((num57 O 4402176).mul (hq.pow 7)).mul (hj.pow 2)).mul ha).mul (hk1.pow 6)).mul hk2).mul hk3).mul (hz.pow 3)).neg).add
    ((((((((num57 O 3892608).mul (hq.pow 7)).mul hb).mul (hk1.pow 6)).mul hk2).mul hk3).mul (hz.pow 3)).neg))).add
    ((((((((((num57 O 2521920).mul (hq.pow 5)).mul hl).mul (hk1.pow 6)).mul hk2).mul hk3).mul (hz.pow 3)).neg).add
    (((((((num57 O 5781632).mul (hq.pow 4)).mul ha).mul (hk1.pow 4)).mul (hk2.pow 2)).mul hk3).mul (hz.pow 2))).add
    (((((((((num57 O 4669760).mul (hq.pow 8)).mul (hj.pow 2)).mul ha).mul (hk1.pow 4)).mul (hk2.pow 2)).mul hk3).mul (hz.pow 2)).add
    ((((((((num57 O 4142208).mul (hq.pow 8)).mul hb).mul (hk1.pow 4)).mul (hk2.pow 2)).mul hk3).mul (hz.pow 2)).add
    (((((((num57 O 2100096).mul (hq.pow 6)).mul hl).mul (hk1.pow 4)).mul (hk2.pow 2)).mul hk3).mul (hz.pow 2))))))) using 1 <;> ring

noncomputable def raw_block2_2 {F : Type} [Field F] (q j a b l k1 k2 k3 : F) : F :=
  (((((-(((↑(568:ℕ):F)*(↑(1024:ℕ):F)+(↑(608:ℕ):F))*q^5*a*k1^2*k2^3*k3))+
    (-(((↑(1248:ℕ):F)*(↑(1024:ℕ):F)+(↑(288:ℕ):F))*q^9*j^2*a*k1^2*k2^3*k3)))+
    ((-(((↑(1117:ℕ):F)*(↑(1024:ℕ):F)+(↑(512:ℕ):F))*q^9*b*k1^2*k2^3*k3))+
    (-(((↑(418:ℕ):F)*(↑(1024:ℕ):F)+(↑(800:ℕ):F))*q^7*l*k1^2*k2^3*k3))))+
    ((((↑(23:ℕ):F)*(↑(1024:ℕ):F)+(↑(64:ℕ):F))*q^10*j^2*a*k2^4*k3+
    ((↑(21:ℕ):F)*(↑(1024:ℕ):F)+(↑(768:ℕ):F))*q^10*b*k2^4*k3)+
    (4032*q^8*l*k2^4*k3+
    (((↑(798:ℕ):F)*(↑(1024:ℕ):F)+(↑(832:ℕ):F))*q^4*a*k1^5*k3^2+
    ((↑(460:ℕ):F)*(↑(1024:ℕ):F)+(↑(256:ℕ):F))*q^8*j^2*a*k1^5*k3^2))))+
    (((((↑(406:ℕ):F)*(↑(1024:ℕ):F)+(↑(896:ℕ):F))*q^8*b*k1^5*k3^2+
    ((↑(227:ℕ):F)*(↑(1024:ℕ):F)+(↑(64:ℕ):F))*q^6*l*k1^5*k3^2)+
    ((-(((↑(468:ℕ):F)*(↑(1024:ℕ):F)+(↑(288:ℕ):F))*q^5*a*k1^3*k2*k3^2))+
    (-(((↑(635:ℕ):F)*(↑(1024:ℕ):F)+(↑(928:ℕ):F))*q^9*j^2*a*k1^3*k2*k3^2))))+
    (((-(((↑(565:ℕ):F)*(↑(1024:ℕ):F)+(↑(128:ℕ):F))*q^9*b*k1^3*k2*k3^2))+
    (-(((↑(238:ℕ):F)*(↑(1024:ℕ):F)+(↑(800:ℕ):F))*q^7*l*k1^3*k2*k3^2)))+
    (((↑(8:ℕ):F)*(↑(1024:ℕ):F)+(↑(448:ℕ):F))*q^6*a*k1*k2^2*k3^2+
    (((↑(83:ℕ):F)*(↑(1024:ℕ):F)+(↑(256:ℕ):F))*q^10*j^2*a*k1*k2^2*k3^2+
    ((↑(76:ℕ):F)*(↑(1024:ℕ):F)+(↑(128:ℕ):F))*q^10*b*k1*k2^2*k3^2)))))

theorem read_block2_2 : read55 h r block2_2 = raw_block2_2 (k h) (j h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[3] (k h)) := rfl

theorem rate_block2_2 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 k3 ε z : F}
    {ra rb rl rk2 rk3 rz : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hk2 : Reduces O (ε^2*z*k2) rk2)
    (hk3 : Reduces O (ε^3*z^2*k3) rk3)
    (hz : Reduces O z rz) :
    Reduces O (ε^11 * z^6 * raw_block2_2 q j a b l k1 k2 k3)
      ((-(582240*ra*rk2^3*rk3*rz))+(-(1144320*rb*rk2^3*rk3*rz))+(-(428832*rl*rk2^3*rk3*rz))+22272*rb*rk2^4*rk3+4032*rl*rk2^4*rk3+817984*ra*rk3^2*rz^2+416640*rb*rk3^2*rz^2+232512*rl*rk3^2*rz^2+(-(479520*ra*rk2*rk3^2*rz))+(-(578688*rb*rk2*rk3^2*rz))+(-(244512*rl*rk2*rk3^2*rz))+8640*ra*rk2^2*rk3^2+77952*rb*rk2^2*rk3^2) := by
  unfold raw_block2_2
  convert ((((((((((((num57 O 582240).mul (hq.pow 5)).mul ha).mul (hk1.pow 2)).mul (hk2.pow 3)).mul hk3).mul hz).neg).add
    (((((((((num57 O 1278240).mul (hq.pow 9)).mul (hj.pow 2)).mul ha).mul (hk1.pow 2)).mul (hk2.pow 3)).mul hk3).mul hz).neg)).add
    (((((((((num57 O 1144320).mul (hq.pow 9)).mul hb).mul (hk1.pow 2)).mul (hk2.pow 3)).mul hk3).mul hz).neg).add
    ((((((((num57 O 428832).mul (hq.pow 7)).mul hl).mul (hk1.pow 2)).mul (hk2.pow 3)).mul hk3).mul hz).neg))).add
    ((((((((num57 O 23616).mul (hq.pow 10)).mul (hj.pow 2)).mul ha).mul (hk2.pow 4)).mul hk3).add
    (((((num57 O 22272).mul (hq.pow 10)).mul hb).mul (hk2.pow 4)).mul hk3)).add
    ((((((num57 O 4032).mul (hq.pow 8)).mul hl).mul (hk2.pow 4)).mul hk3).add
    (((((((num57 O 817984).mul (hq.pow 4)).mul ha).mul (hk1.pow 5)).mul (hk3.pow 2)).mul (hz.pow 2)).add
    (((((((num57 O 471296).mul (hq.pow 8)).mul (hj.pow 2)).mul ha).mul (hk1.pow 5)).mul (hk3.pow 2)).mul (hz.pow 2)))))).add
    (((((((((num57 O 416640).mul (hq.pow 8)).mul hb).mul (hk1.pow 5)).mul (hk3.pow 2)).mul (hz.pow 2)).add
    ((((((num57 O 232512).mul (hq.pow 6)).mul hl).mul (hk1.pow 5)).mul (hk3.pow 2)).mul (hz.pow 2))).add
    (((((((((num57 O 479520).mul (hq.pow 5)).mul ha).mul (hk1.pow 3)).mul hk2).mul (hk3.pow 2)).mul hz).neg).add
    (((((((((num57 O 651168).mul (hq.pow 9)).mul (hj.pow 2)).mul ha).mul (hk1.pow 3)).mul hk2).mul (hk3.pow 2)).mul hz).neg))).add
    ((((((((((num57 O 578688).mul (hq.pow 9)).mul hb).mul (hk1.pow 3)).mul hk2).mul (hk3.pow 2)).mul hz).neg).add
    ((((((((num57 O 244512).mul (hq.pow 7)).mul hl).mul (hk1.pow 3)).mul hk2).mul (hk3.pow 2)).mul hz).neg)).add
    (((((((num57 O 8640).mul (hq.pow 6)).mul ha).mul hk1).mul (hk2.pow 2)).mul (hk3.pow 2)).add
    ((((((((num57 O 85248).mul (hq.pow 10)).mul (hj.pow 2)).mul ha).mul hk1).mul (hk2.pow 2)).mul (hk3.pow 2)).add
    ((((((num57 O 77952).mul (hq.pow 10)).mul hb).mul hk1).mul (hk2.pow 2)).mul (hk3.pow 2))))))) using 1 <;> ring

noncomputable def raw_block2_3 {F : Type} [Field F] (q j a b l k1 k2 k3 k4 : F) : F :=
  ((((((↑(21:ℕ):F)*(↑(1024:ℕ):F)+(↑(384:ℕ):F))*q^8*l*k1*k2^2*k3^2+
    ((↑(4:ℕ):F)*(↑(1024:ℕ):F)+(↑(224:ℕ):F))*q^6*a*k1^2*k3^3)+
    (((↑(15:ℕ):F)*(↑(1024:ℕ):F)+(↑(480:ℕ):F))*q^10*j^2*a*k1^2*k3^3+
    ((↑(13:ℕ):F)*(↑(1024:ℕ):F)+(↑(896:ℕ):F))*q^10*b*k1^2*k3^3))+
    ((((↑(4:ℕ):F)*(↑(1024:ℕ):F)+(↑(800:ℕ):F))*q^8*l*k1^2*k3^3+
    (-(((↑(741:ℕ):F)*(↑(1024:ℕ):F)+(↑(0:ℕ):F))*q^3*a*k1^7*k4)))+
    ((-(((↑(204:ℕ):F)*(↑(1024:ℕ):F)+(↑(864:ℕ):F))*q^7*j^2*a*k1^7*k4))+
    ((-(((↑(180:ℕ):F)*(↑(1024:ℕ):F)+(↑(576:ℕ):F))*q^7*b*k1^7*k4))+
    (-(((↑(136:ℕ):F)*(↑(1024:ℕ):F)+(↑(416:ℕ):F))*q^5*l*k1^7*k4))))))+
    (((((↑(1277:ℕ):F)*(↑(1024:ℕ):F)+(↑(320:ℕ):F))*q^4*a*k1^5*k2*k4+
    ((↑(609:ℕ):F)*(↑(1024:ℕ):F)+(↑(192:ℕ):F))*q^8*j^2*a*k1^5*k2*k4)+
    (((↑(537:ℕ):F)*(↑(1024:ℕ):F)+(↑(384:ℕ):F))*q^8*b*k1^5*k2*k4+
    ((↑(328:ℕ):F)*(↑(1024:ℕ):F)+(↑(896:ℕ):F))*q^6*l*k1^5*k2*k4))+
    (((-(((↑(443:ℕ):F)*(↑(1024:ℕ):F)+(↑(640:ℕ):F))*q^5*a*k1^3*k2^2*k4))+
    (-(((↑(441:ℕ):F)*(↑(1024:ℕ):F)+(↑(160:ℕ):F))*q^9*j^2*a*k1^3*k2^2*k4)))+
    ((-(((↑(390:ℕ):F)*(↑(1024:ℕ):F)+(↑(192:ℕ):F))*q^9*b*k1^3*k2^2*k4))+
    ((-(((↑(183:ℕ):F)*(↑(1024:ℕ):F)+(↑(480:ℕ):F))*q^7*l*k1^3*k2^2*k4))+
    ((↑(15:ℕ):F)*(↑(1024:ℕ):F)+(↑(960:ℕ):F))*q^6*a*k1*k2^3*k4)))))

theorem read_block2_3 : read55 h r block2_3 = raw_block2_3 (k h) (j h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[3] (k h)) (δ^[4] (k h)) := rfl

theorem rate_block2_3 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 k3 k4 ε z : F}
    {ra rb rl rk2 rk3 rk4 rz : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hk2 : Reduces O (ε^2*z*k2) rk2)
    (hk3 : Reduces O (ε^3*z^2*k3) rk3)
    (hk4 : Reduces O (ε^4*z^3*k4) rk4)
    (hz : Reduces O z rz) :
    Reduces O (ε^11 * z^6 * raw_block2_3 q j a b l k1 k2 k3 k4)
      (21888*rl*rk2^2*rk3^2+4320*ra*rk3^3+14208*rb*rk3^3+4896*rl*rk3^3+(-(758784*ra*rk4*rz^3))+(-(184896*rb*rk4*rz^3))+(-(139680*rl*rk4*rz^3))+1307968*ra*rk2*rk4*rz^2+550272*rb*rk2*rk4*rz^2+336768*rl*rk2*rk4*rz^2+(-(454272*ra*rk2^2*rk4*rz))+(-(399552*rb*rk2^2*rk4*rz))+(-(187872*rl*rk2^2*rk4*rz))+16320*ra*rk2^3*rk4) := by
  unfold raw_block2_3
  convert ((((((((((num57 O 21888).mul (hq.pow 8)).mul hl).mul hk1).mul (hk2.pow 2)).mul (hk3.pow 2)).add
    (((((num57 O 4320).mul (hq.pow 6)).mul ha).mul (hk1.pow 2)).mul (hk3.pow 3))).add
    (((((((num57 O 15840).mul (hq.pow 10)).mul (hj.pow 2)).mul ha).mul (hk1.pow 2)).mul (hk3.pow 3)).add
    (((((num57 O 14208).mul (hq.pow 10)).mul hb).mul (hk1.pow 2)).mul (hk3.pow 3)))).add
    (((((((num57 O 4896).mul (hq.pow 8)).mul hl).mul (hk1.pow 2)).mul (hk3.pow 3)).add
    (((((((num57 O 758784).mul (hq.pow 3)).mul ha).mul (hk1.pow 7)).mul hk4).mul (hz.pow 3)).neg)).add
    (((((((((num57 O 209760).mul (hq.pow 7)).mul (hj.pow 2)).mul ha).mul (hk1.pow 7)).mul hk4).mul (hz.pow 3)).neg).add
    ((((((((num57 O 184896).mul (hq.pow 7)).mul hb).mul (hk1.pow 7)).mul hk4).mul (hz.pow 3)).neg).add
    (((((((num57 O 139680).mul (hq.pow 5)).mul hl).mul (hk1.pow 7)).mul hk4).mul (hz.pow 3)).neg))))).add
    ((((((((((num57 O 1307968).mul (hq.pow 4)).mul ha).mul (hk1.pow 5)).mul hk2).mul hk4).mul (hz.pow 2)).add
    ((((((((num57 O 623808).mul (hq.pow 8)).mul (hj.pow 2)).mul ha).mul (hk1.pow 5)).mul hk2).mul hk4).mul (hz.pow 2))).add
    ((((((((num57 O 550272).mul (hq.pow 8)).mul hb).mul (hk1.pow 5)).mul hk2).mul hk4).mul (hz.pow 2)).add
    (((((((num57 O 336768).mul (hq.pow 6)).mul hl).mul (hk1.pow 5)).mul hk2).mul hk4).mul (hz.pow 2)))).add
    ((((((((((num57 O 454272).mul (hq.pow 5)).mul ha).mul (hk1.pow 3)).mul (hk2.pow 2)).mul hk4).mul hz).neg).add
    (((((((((num57 O 451744).mul (hq.pow 9)).mul (hj.pow 2)).mul ha).mul (hk1.pow 3)).mul (hk2.pow 2)).mul hk4).mul hz).neg)).add
    (((((((((num57 O 399552).mul (hq.pow 9)).mul hb).mul (hk1.pow 3)).mul (hk2.pow 2)).mul hk4).mul hz).neg).add
    (((((((((num57 O 187872).mul (hq.pow 7)).mul hl).mul (hk1.pow 3)).mul (hk2.pow 2)).mul hk4).mul hz).neg).add
    ((((((num57 O 16320).mul (hq.pow 6)).mul ha).mul hk1).mul (hk2.pow 3)).mul hk4)))))) using 1 <;> ring

noncomputable def raw_block2_4 {F : Type} [Field F] (q j a b l k1 k2 k3 k4 k5 : F) : F :=
  ((((((↑(45:ℕ):F)*(↑(1024:ℕ):F)+(↑(960:ℕ):F))*q^10*j^2*a*k1*k2^3*k4+
    ((↑(41:ℕ):F)*(↑(1024:ℕ):F)+(↑(256:ℕ):F))*q^10*b*k1*k2^3*k4)+
    (((↑(14:ℕ):F)*(↑(1024:ℕ):F)+(↑(64:ℕ):F))*q^8*l*k1*k2^3*k4+
    (-(((↑(164:ℕ):F)*(↑(1024:ℕ):F)+(↑(832:ℕ):F))*q^5*a*k1^4*k3*k4))))+
    (((-(((↑(111:ℕ):F)*(↑(1024:ℕ):F)+(↑(192:ℕ):F))*q^9*j^2*a*k1^4*k3*k4))+
    (-(((↑(97:ℕ):F)*(↑(1024:ℕ):F)+(↑(704:ℕ):F))*q^9*b*k1^4*k3*k4)))+
    ((-(((↑(49:ℕ):F)*(↑(1024:ℕ):F)+(↑(512:ℕ):F))*q^7*l*k1^4*k3*k4))+
    (((↑(40:ℕ):F)*(↑(1024:ℕ):F)+(↑(800:ℕ):F))*q^6*a*k1^2*k2*k3*k4+
    ((↑(72:ℕ):F)*(↑(1024:ℕ):F)+(↑(288:ℕ):F))*q^10*j^2*a*k1^2*k2*k3*k4))))+
    (((((↑(64:ℕ):F)*(↑(1024:ℕ):F)+(↑(128:ℕ):F))*q^10*b*k1^2*k2*k3*k4+
    ((↑(24:ℕ):F)*(↑(1024:ℕ):F)+(↑(480:ℕ):F))*q^8*l*k1^2*k2*k3*k4)+
    (((↑(5:ℕ):F)*(↑(1024:ℕ):F)+(↑(480:ℕ):F))*q^6*a*k1^3*k4^2+
    ((↑(4:ℕ):F)*(↑(1024:ℕ):F)+(↑(288:ℕ):F))*q^10*j^2*a*k1^3*k4^2))+
    ((3840*q^10*b*k1^3*k4^2+
    1632*q^8*l*k1^3*k4^2)+
    (((↑(87:ℕ):F)*(↑(1024:ℕ):F)+(↑(896:ℕ):F))*q^4*a*k1^6*k5+
    (((↑(25:ℕ):F)*(↑(1024:ℕ):F)+(↑(480:ℕ):F))*q^8*j^2*a*k1^6*k5+
    ((↑(22:ℕ):F)*(↑(1024:ℕ):F)+(↑(320:ℕ):F))*q^8*b*k1^6*k5)))))

theorem read_block2_4 : read55 h r block2_4 = raw_block2_4 (k h) (j h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[3] (k h)) (δ^[4] (k h)) (δ^[5] (k h)) := rfl

theorem rate_block2_4 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 k3 k4 k5 ε z : F}
    {ra rb rl rk2 rk3 rk4 rk5 rz : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hk2 : Reduces O (ε^2*z*k2) rk2)
    (hk3 : Reduces O (ε^3*z^2*k3) rk3)
    (hk4 : Reduces O (ε^4*z^3*k4) rk4)
    (hk5 : Reduces O (ε^5*z^4*k5) rk5)
    (hz : Reduces O z rz) :
    Reduces O (ε^11 * z^6 * raw_block2_4 q j a b l k1 k2 k3 k4 k5)
      (42240*rb*rk2^3*rk4+14400*rl*rk2^3*rk4+(-(168768*ra*rk3*rk4*rz))+(-(100032*rb*rk3*rk4*rz))+(-(50688*rl*rk3*rk4*rz))+41760*ra*rk2*rk3*rk4+65664*rb*rk2*rk3*rk4+25056*rl*rk2*rk3*rk4+5600*ra*rk4^2+3840*rb*rk4^2+1632*rl*rk4^2+89984*ra*rk5*rz^2+22848*rb*rk5*rz^2) := by
  unfold raw_block2_4
  convert (((((((((((num57 O 47040).mul (hq.pow 10)).mul (hj.pow 2)).mul ha).mul hk1).mul (hk2.pow 3)).mul hk4).add
    ((((((num57 O 42240).mul (hq.pow 10)).mul hb).mul hk1).mul (hk2.pow 3)).mul hk4)).add
    (((((((num57 O 14400).mul (hq.pow 8)).mul hl).mul hk1).mul (hk2.pow 3)).mul hk4).add
    ((((((((num57 O 168768).mul (hq.pow 5)).mul ha).mul (hk1.pow 4)).mul hk3).mul hk4).mul hz).neg))).add
    (((((((((((num57 O 113856).mul (hq.pow 9)).mul (hj.pow 2)).mul ha).mul (hk1.pow 4)).mul hk3).mul hk4).mul hz).neg).add
    ((((((((num57 O 100032).mul (hq.pow 9)).mul hb).mul (hk1.pow 4)).mul hk3).mul hk4).mul hz).neg)).add
    (((((((((num57 O 50688).mul (hq.pow 7)).mul hl).mul (hk1.pow 4)).mul hk3).mul hk4).mul hz).neg).add
    ((((((((num57 O 41760).mul (hq.pow 6)).mul ha).mul (hk1.pow 2)).mul hk2).mul hk3).mul hk4).add
    ((((((((num57 O 74016).mul (hq.pow 10)).mul (hj.pow 2)).mul ha).mul (hk1.pow 2)).mul hk2).mul hk3).mul hk4))))).add
    ((((((((((num57 O 65664).mul (hq.pow 10)).mul hb).mul (hk1.pow 2)).mul hk2).mul hk3).mul hk4).add
    (((((((num57 O 25056).mul (hq.pow 8)).mul hl).mul (hk1.pow 2)).mul hk2).mul hk3).mul hk4)).add
    ((((((num57 O 5600).mul (hq.pow 6)).mul ha).mul (hk1.pow 3)).mul (hk4.pow 2)).add
    ((((((num57 O 4384).mul (hq.pow 10)).mul (hj.pow 2)).mul ha).mul (hk1.pow 3)).mul (hk4.pow 2)))).add
    (((((((num57 O 3840).mul (hq.pow 10)).mul hb).mul (hk1.pow 3)).mul (hk4.pow 2)).add
    (((((num57 O 1632).mul (hq.pow 8)).mul hl).mul (hk1.pow 3)).mul (hk4.pow 2))).add
    (((((((num57 O 89984).mul (hq.pow 4)).mul ha).mul (hk1.pow 6)).mul hk5).mul (hz.pow 2)).add
    ((((((((num57 O 26080).mul (hq.pow 8)).mul (hj.pow 2)).mul ha).mul (hk1.pow 6)).mul hk5).mul (hz.pow 2)).add
    ((((((num57 O 22848).mul (hq.pow 8)).mul hb).mul (hk1.pow 6)).mul hk5).mul (hz.pow 2))))))) using 1 <;> ring

noncomputable def raw_block2_5 {F : Type} [Field F] (q j a b l k1 k2 k3 k5 k6 : F) : F :=
  ((((((↑(17:ℕ):F)*(↑(1024:ℕ):F)+(↑(352:ℕ):F))*q^6*l*k1^6*k5+
    (-(((↑(112:ℕ):F)*(↑(1024:ℕ):F)+(↑(608:ℕ):F))*q^5*a*k1^4*k2*k5)))+
    ((-(((↑(61:ℕ):F)*(↑(1024:ℕ):F)+(↑(160:ℕ):F))*q^9*j^2*a*k1^4*k2*k5))+
    (-(((↑(53:ℕ):F)*(↑(1024:ℕ):F)+(↑(448:ℕ):F))*q^9*b*k1^4*k2*k5))))+
    (((-(((↑(31:ℕ):F)*(↑(1024:ℕ):F)+(↑(416:ℕ):F))*q^7*l*k1^4*k2*k5))+
    ((↑(20:ℕ):F)*(↑(1024:ℕ):F)+(↑(64:ℕ):F))*q^6*a*k1^2*k2^2*k5)+
    (((↑(24:ℕ):F)*(↑(1024:ℕ):F)+(↑(672:ℕ):F))*q^10*j^2*a*k1^2*k2^2*k5+
    (((↑(21:ℕ):F)*(↑(1024:ℕ):F)+(↑(576:ℕ):F))*q^10*b*k1^2*k2^2*k5+
    ((↑(9:ℕ):F)*(↑(1024:ℕ):F)+(↑(288:ℕ):F))*q^8*l*k1^2*k2^2*k5))))+
    (((((↑(9:ℕ):F)*(↑(1024:ℕ):F)+(↑(512:ℕ):F))*q^6*a*k1^3*k3*k5+
    ((↑(7:ℕ):F)*(↑(1024:ℕ):F)+(↑(768:ℕ):F))*q^10*j^2*a*k1^3*k3*k5)+
    (((↑(6:ℕ):F)*(↑(1024:ℕ):F)+(↑(768:ℕ):F))*q^10*b*k1^3*k3*k5+
    3072*q^8*l*k1^3*k3*k5))+
    (((-(((↑(7:ℕ):F)*(↑(1024:ℕ):F)+(↑(512:ℕ):F))*q^5*a*k1^5*k6))+
    (-(2880*q^9*j^2*a*k1^5*k6)))+
    ((-(2496*q^9*b*k1^5*k6))+
    ((-(1728*q^7*l*k1^5*k6))+
    ((↑(5:ℕ):F)*(↑(1024:ℕ):F)+(↑(416:ℕ):F))*q^6*a*k1^3*k2*k6)))))

theorem read_block2_5 : read55 h r block2_5 = raw_block2_5 (k h) (j h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[3] (k h)) (δ^[5] (k h)) (δ^[6] (k h)) := rfl

theorem rate_block2_5 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 k3 k5 k6 ε z : F}
    {ra rb rl rk2 rk3 rk5 rk6 rz : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hk2 : Reduces O (ε^2*z*k2) rk2)
    (hk3 : Reduces O (ε^3*z^2*k3) rk3)
    (hk5 : Reduces O (ε^5*z^4*k5) rk5)
    (hk6 : Reduces O (ε^6*z^5*k6) rk6)
    (hz : Reduces O z rz) :
    Reduces O (ε^11 * z^6 * raw_block2_5 q j a b l k1 k2 k3 k5 k6)
      (17760*rl*rk5*rz^2+(-(115296*ra*rk2*rk5*rz))+(-(54720*rb*rk2*rk5*rz))+(-(32160*rl*rk2*rk5*rz))+20544*ra*rk2^2*rk5+22080*rb*rk2^2*rk5+9504*rl*rk2^2*rk5+9728*ra*rk3*rk5+6912*rb*rk3*rk5+3072*rl*rk3*rk5+(-(7680*ra*rk6*rz))+(-(2496*rb*rk6*rz))+(-(1728*rl*rk6*rz))+5536*ra*rk2*rk6) := by
  unfold raw_block2_5
  convert ((((((((((num57 O 17760).mul (hq.pow 6)).mul hl).mul (hk1.pow 6)).mul hk5).mul (hz.pow 2)).add
    ((((((((num57 O 115296).mul (hq.pow 5)).mul ha).mul (hk1.pow 4)).mul hk2).mul hk5).mul hz).neg)).add
    ((((((((((num57 O 62624).mul (hq.pow 9)).mul (hj.pow 2)).mul ha).mul (hk1.pow 4)).mul hk2).mul hk5).mul hz).neg).add
    ((((((((num57 O 54720).mul (hq.pow 9)).mul hb).mul (hk1.pow 4)).mul hk2).mul hk5).mul hz).neg))).add
    ((((((((((num57 O 32160).mul (hq.pow 7)).mul hl).mul (hk1.pow 4)).mul hk2).mul hk5).mul hz).neg).add
    ((((((num57 O 20544).mul (hq.pow 6)).mul ha).mul (hk1.pow 2)).mul (hk2.pow 2)).mul hk5)).add
    ((((((((num57 O 25248).mul (hq.pow 10)).mul (hj.pow 2)).mul ha).mul (hk1.pow 2)).mul (hk2.pow 2)).mul hk5).add
    (((((((num57 O 22080).mul (hq.pow 10)).mul hb).mul (hk1.pow 2)).mul (hk2.pow 2)).mul hk5).add
    ((((((num57 O 9504).mul (hq.pow 8)).mul hl).mul (hk1.pow 2)).mul (hk2.pow 2)).mul hk5))))).add
    (((((((((num57 O 9728).mul (hq.pow 6)).mul ha).mul (hk1.pow 3)).mul hk3).mul hk5).add
    (((((((num57 O 7936).mul (hq.pow 10)).mul (hj.pow 2)).mul ha).mul (hk1.pow 3)).mul hk3).mul hk5)).add
    (((((((num57 O 6912).mul (hq.pow 10)).mul hb).mul (hk1.pow 3)).mul hk3).mul hk5).add
    ((((((num57 O 3072).mul (hq.pow 8)).mul hl).mul (hk1.pow 3)).mul hk3).mul hk5))).add
    (((((((((num57 O 7680).mul (hq.pow 5)).mul ha).mul (hk1.pow 5)).mul hk6).mul hz).neg).add
    ((((((((num57 O 2880).mul (hq.pow 9)).mul (hj.pow 2)).mul ha).mul (hk1.pow 5)).mul hk6).mul hz).neg)).add
    ((((((((num57 O 2496).mul (hq.pow 9)).mul hb).mul (hk1.pow 5)).mul hk6).mul hz).neg).add
    ((((((((num57 O 1728).mul (hq.pow 7)).mul hl).mul (hk1.pow 5)).mul hk6).mul hz).neg).add
    ((((((num57 O 5536).mul (hq.pow 6)).mul ha).mul (hk1.pow 3)).mul hk2).mul hk6)))))) using 1 <;> ring

noncomputable def raw_block2_6 {F : Type} [Field F] (q j a b l k1 k2 k3 k4 k6 j2 : F) : F :=
  ((((((↑(4:ℕ):F)*(↑(1024:ℕ):F)+(↑(352:ℕ):F))*q^10*j^2*a*k1^3*k2*k6+
    3840*q^10*b*k1^3*k2*k6)+
    (1824*q^8*l*k1^3*k2*k6+
    (-(((↑(322:ℕ):F)*(↑(1024:ℕ):F)+(↑(512:ℕ):F))*q^6*j*a*k1^9*j2))))+
    ((((↑(2104:ℕ):F)*(↑(1024:ℕ):F)+(↑(768:ℕ):F))*q^7*j*a*k1^7*k2*j2+
    (-(((↑(4526:ℕ):F)*(↑(1024:ℕ):F)+(↑(288:ℕ):F))*q^8*j*a*k1^5*k2^2*j2)))+
    (((↑(3519:ℕ):F)*(↑(1024:ℕ):F)+(↑(272:ℕ):F))*q^9*j*a*k1^3*k2^3*j2+
    ((-(((↑(670:ℕ):F)*(↑(1024:ℕ):F)+(↑(928:ℕ):F))*q^10*j*a*k1*k2^4*j2))+
    (-(((↑(745:ℕ):F)*(↑(1024:ℕ):F)+(↑(64:ℕ):F))*q^8*j*a*k1^6*k3*j2))))))+
    (((((↑(2509:ℕ):F)*(↑(1024:ℕ):F)+(↑(480:ℕ):F))*q^9*j*a*k1^4*k2*k3*j2+
    (-(((↑(1915:ℕ):F)*(↑(1024:ℕ):F)+(↑(80:ℕ):F))*q^10*j*a*k1^2*k2^2*k3*j2)))+
    (((↑(73:ℕ):F)*(↑(1024:ℕ):F)+(↑(992:ℕ):F))*q^11*j*a*k2^3*k3*j2+
    (-(((↑(304:ℕ):F)*(↑(1024:ℕ):F)+(↑(416:ℕ):F))*q^10*j*a*k1^3*k3^2*j2))))+
    ((((↑(146:ℕ):F)*(↑(1024:ℕ):F)+(↑(64:ℕ):F))*q^11*j*a*k1*k2*k3^2*j2+
    ((↑(145:ℕ):F)*(↑(1024:ℕ):F)+(↑(800:ℕ):F))*q^9*j*a*k1^5*k4*j2)+
    ((-(((↑(397:ℕ):F)*(↑(1024:ℕ):F)+(↑(160:ℕ):F))*q^10*j*a*k1^3*k2*k4*j2))+
    (((↑(122:ℕ):F)*(↑(1024:ℕ):F)+(↑(0:ℕ):F))*q^11*j*a*k1*k2^2*k4*j2+
    ((↑(58:ℕ):F)*(↑(1024:ℕ):F)+(↑(720:ℕ):F))*q^11*j*a*k1^2*k3*k4*j2)))))

theorem read_block2_6 : read55 h r block2_6 = raw_block2_6 (k h) (j h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[3] (k h)) (δ^[4] (k h)) (δ^[6] (k h)) (δ^[2] (j h)) := rfl

theorem rate_block2_6 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 k3 k4 k6 j2 ε z : F}
    {ra rb rl rk2 rk3 rk4 rk6 rj2 rz : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hk2 : Reduces O (ε^2*z*k2) rk2)
    (hk3 : Reduces O (ε^3*z^2*k3) rk3)
    (hk4 : Reduces O (ε^4*z^3*k4) rk4)
    (hk6 : Reduces O (ε^6*z^5*k6) rk6)
    (hj2 : Reduces O (ε^2*z*j2) rj2)
    (hz : Reduces O z rz) :
    Reduces O (ε^11 * z^6 * raw_block2_6 q j a b l k1 k2 k3 k4 k6 j2)
      (3840*rb*rk2*rk6+1824*rl*rk2*rk6) := by
  unfold raw_block2_6
  convert (((((((((((num57 O 4448).mul (hq.pow 10)).mul (hj.pow 2)).mul ha).mul (hk1.pow 3)).mul hk2).mul hk6).add
    ((((((num57 O 3840).mul (hq.pow 10)).mul hb).mul (hk1.pow 3)).mul hk2).mul hk6)).add
    (((((((num57 O 1824).mul (hq.pow 8)).mul hl).mul (hk1.pow 3)).mul hk2).mul hk6).add
    ((((((((num57 O 330240).mul (hq.pow 6)).mul hj).mul ha).mul (hk1.pow 9)).mul hj2).mul (hz.pow 5)).neg))).add
    ((((((((((num57 O 2155264).mul (hq.pow 7)).mul hj).mul ha).mul (hk1.pow 7)).mul hk2).mul hj2).mul (hz.pow 4)).add
    (((((((((num57 O 4634912).mul (hq.pow 8)).mul hj).mul ha).mul (hk1.pow 5)).mul (hk2.pow 2)).mul hj2).mul (hz.pow 3)).neg)).add
    (((((((((num57 O 3603728).mul (hq.pow 9)).mul hj).mul ha).mul (hk1.pow 3)).mul (hk2.pow 3)).mul hj2).mul (hz.pow 2)).add
    ((((((((((num57 O 687008).mul (hq.pow 10)).mul hj).mul ha).mul hk1).mul (hk2.pow 4)).mul hj2).mul hz).neg).add
    (((((((((num57 O 762944).mul (hq.pow 8)).mul hj).mul ha).mul (hk1.pow 6)).mul hk3).mul hj2).mul (hz.pow 3)).neg))))).add
    ((((((((((((num57 O 2569696).mul (hq.pow 9)).mul hj).mul ha).mul (hk1.pow 4)).mul hk2).mul hk3).mul hj2).mul (hz.pow 2)).add
    ((((((((((num57 O 1961040).mul (hq.pow 10)).mul hj).mul ha).mul (hk1.pow 2)).mul (hk2.pow 2)).mul hk3).mul hj2).mul hz).neg)).add
    ((((((((num57 O 75744).mul (hq.pow 11)).mul hj).mul ha).mul (hk2.pow 3)).mul hk3).mul hj2).add
    (((((((((num57 O 311712).mul (hq.pow 10)).mul hj).mul ha).mul (hk1.pow 3)).mul (hk3.pow 2)).mul hj2).mul hz).neg))).add
    ((((((((((num57 O 149568).mul (hq.pow 11)).mul hj).mul ha).mul hk1).mul hk2).mul (hk3.pow 2)).mul hj2).add
    ((((((((num57 O 149280).mul (hq.pow 9)).mul hj).mul ha).mul (hk1.pow 5)).mul hk4).mul hj2).mul (hz.pow 2))).add
    (((((((((((num57 O 406688).mul (hq.pow 10)).mul hj).mul ha).mul (hk1.pow 3)).mul hk2).mul hk4).mul hj2).mul hz).neg).add
    (((((((((num57 O 124928).mul (hq.pow 11)).mul hj).mul ha).mul hk1).mul (hk2.pow 2)).mul hk4).mul hj2).add
    ((((((((num57 O 60112).mul (hq.pow 11)).mul hj).mul ha).mul (hk1.pow 2)).mul hk3).mul hk4).mul hj2)))))) using 1 <;> ring

noncomputable def raw_block2_7 {F : Type} [Field F] (q j a b l k1 k2 k5 k6 j2 : F) : F :=
  (((((-(((↑(23:ℕ):F)*(↑(1024:ℕ):F)+(↑(640:ℕ):F))*q^10*j*a*k1^4*k5*j2))+
    ((↑(41:ℕ):F)*(↑(1024:ℕ):F)+(↑(608:ℕ):F))*q^11*j*a*k1^2*k2*k5*j2)+
    (3504*q^11*j*a*k1^3*k6*j2+
    ((↑(42:ℕ):F)*(↑(1024:ℕ):F)+(↑(608:ℕ):F))*q^8*a*k1^7*j2^2))+
    ((((↑(8:ℕ):F)*(↑(1024:ℕ):F)+(↑(864:ℕ):F))*q^12*j^2*a*k1^7*j2^2+
    ((↑(6:ℕ):F)*(↑(1024:ℕ):F)+(↑(0:ℕ):F))*q^12*b*k1^7*j2^2)+
    (((↑(5:ℕ):F)*(↑(1024:ℕ):F)+(↑(640:ℕ):F))*q^10*l*k1^7*j2^2+
    ((-(((↑(159:ℕ):F)*(↑(1024:ℕ):F)+(↑(112:ℕ):F))*q^9*a*k1^5*k2*j2^2))+
    ((↑(247:ℕ):F)*(↑(1024:ℕ):F)+(↑(960:ℕ):F))*q^13*j^2*a*k1^5*k2*j2^2))))+
    (((((↑(206:ℕ):F)*(↑(1024:ℕ):F)+(↑(928:ℕ):F))*q^13*b*k1^5*k2*j2^2+
    (-(480*q^11*l*k1^5*k2*j2^2)))+
    (((↑(242:ℕ):F)*(↑(1024:ℕ):F)+(↑(624:ℕ):F))*q^10*a*k1^3*k2^2*j2^2+
    ((↑(466:ℕ):F)*(↑(1024:ℕ):F)+(↑(896:ℕ):F))*q^14*j^2*a*k1^3*k2^2*j2^2))+
    ((((↑(403:ℕ):F)*(↑(1024:ℕ):F)+(↑(320:ℕ):F))*q^14*b*k1^3*k2^2*j2^2+
    ((↑(151:ℕ):F)*(↑(1024:ℕ):F)+(↑(992:ℕ):F))*q^12*l*k1^3*k2^2*j2^2)+
    (((↑(172:ℕ):F)*(↑(1024:ℕ):F)+(↑(992:ℕ):F))*q^11*a*k1*k2^3*j2^2+
    (((↑(27:ℕ):F)*(↑(1024:ℕ):F)+(↑(384:ℕ):F))*q^15*j^2*a*k1*k2^3*j2^2+
    ((↑(24:ℕ):F)*(↑(1024:ℕ):F)+(↑(480:ℕ):F))*q^15*b*k1*k2^3*j2^2)))))

theorem read_block2_7 : read55 h r block2_7 = raw_block2_7 (k h) (j h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[5] (k h)) (δ^[6] (k h)) (δ^[2] (j h)) := rfl

theorem rate_block2_7 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 k5 k6 j2 ε z : F}
    {ra rb rl rk2 rk5 rk6 rj2 rz : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hk2 : Reduces O (ε^2*z*k2) rk2)
    (hk5 : Reduces O (ε^5*z^4*k5) rk5)
    (hk6 : Reduces O (ε^6*z^5*k6) rk6)
    (hj2 : Reduces O (ε^2*z*j2) rj2)
    (hz : Reduces O z rz) :
    Reduces O (ε^11 * z^6 * raw_block2_7 q j a b l k1 k2 k5 k6 j2)
      (43616*ra*rj2^2*rz^4+6144*rb*rj2^2*rz^4+5760*rl*rj2^2*rz^4+(-(162928*ra*rk2*rj2^2*rz^3))+211872*rb*rk2*rj2^2*rz^3+(-(480*rl*rk2*rj2^2*rz^3))+248432*ra*rk2^2*rj2^2*rz^2+412992*rb*rk2^2*rj2^2*rz^2+155616*rl*rk2^2*rj2^2*rz^2+177120*ra*rk2^3*rj2^2*rz+25056*rb*rk2^3*rj2^2*rz) := by
  unfold raw_block2_7
  convert (((((((((((((num57 O 24192).mul (hq.pow 10)).mul hj).mul ha).mul (hk1.pow 4)).mul hk5).mul hj2).mul hz).neg).add
    ((((((((num57 O 42592).mul (hq.pow 11)).mul hj).mul ha).mul (hk1.pow 2)).mul hk2).mul hk5).mul hj2)).add
    ((((((((num57 O 3504).mul (hq.pow 11)).mul hj).mul ha).mul (hk1.pow 3)).mul hk6).mul hj2).add
    ((((((num57 O 43616).mul (hq.pow 8)).mul ha).mul (hk1.pow 7)).mul (hj2.pow 2)).mul (hz.pow 4)))).add
    (((((((((num57 O 9056).mul (hq.pow 12)).mul (hj.pow 2)).mul ha).mul (hk1.pow 7)).mul (hj2.pow 2)).mul (hz.pow 4)).add
    ((((((num57 O 6144).mul (hq.pow 12)).mul hb).mul (hk1.pow 7)).mul (hj2.pow 2)).mul (hz.pow 4))).add
    (((((((num57 O 5760).mul (hq.pow 10)).mul hl).mul (hk1.pow 7)).mul (hj2.pow 2)).mul (hz.pow 4)).add
    (((((((((num57 O 162928).mul (hq.pow 9)).mul ha).mul (hk1.pow 5)).mul hk2).mul (hj2.pow 2)).mul (hz.pow 3)).neg).add
    ((((((((num57 O 253888).mul (hq.pow 13)).mul (hj.pow 2)).mul ha).mul (hk1.pow 5)).mul hk2).mul (hj2.pow 2)).mul (hz.pow 3)))))).add
    ((((((((((num57 O 211872).mul (hq.pow 13)).mul hb).mul (hk1.pow 5)).mul hk2).mul (hj2.pow 2)).mul (hz.pow 3)).add
    ((((((((num57 O 480).mul (hq.pow 11)).mul hl).mul (hk1.pow 5)).mul hk2).mul (hj2.pow 2)).mul (hz.pow 3)).neg)).add
    ((((((((num57 O 248432).mul (hq.pow 10)).mul ha).mul (hk1.pow 3)).mul (hk2.pow 2)).mul (hj2.pow 2)).mul (hz.pow 2)).add
    ((((((((num57 O 478080).mul (hq.pow 14)).mul (hj.pow 2)).mul ha).mul (hk1.pow 3)).mul (hk2.pow 2)).mul (hj2.pow 2)).mul (hz.pow 2)))).add
    (((((((((num57 O 412992).mul (hq.pow 14)).mul hb).mul (hk1.pow 3)).mul (hk2.pow 2)).mul (hj2.pow 2)).mul (hz.pow 2)).add
    (((((((num57 O 155616).mul (hq.pow 12)).mul hl).mul (hk1.pow 3)).mul (hk2.pow 2)).mul (hj2.pow 2)).mul (hz.pow 2))).add
    ((((((((num57 O 177120).mul (hq.pow 11)).mul ha).mul hk1).mul (hk2.pow 3)).mul (hj2.pow 2)).mul hz).add
    (((((((((num57 O 28032).mul (hq.pow 15)).mul (hj.pow 2)).mul ha).mul hk1).mul (hk2.pow 3)).mul (hj2.pow 2)).mul hz).add
    (((((((num57 O 25056).mul (hq.pow 15)).mul hb).mul hk1).mul (hk2.pow 3)).mul (hj2.pow 2)).mul hz)))))) using 1 <;> ring

noncomputable def raw_block2_8 {F : Type} [Field F] (q j a b l k1 k2 k3 k4 j2 : F) : F :=
  ((((((↑(8:ℕ):F)*(↑(1024:ℕ):F)+(↑(736:ℕ):F))*q^13*l*k1*k2^3*j2^2+
    ((↑(62:ℕ):F)*(↑(1024:ℕ):F)+(↑(496:ℕ):F))*q^10*a*k1^4*k3*j2^2)+
    (((↑(107:ℕ):F)*(↑(1024:ℕ):F)+(↑(352:ℕ):F))*q^14*j^2*a*k1^4*k3*j2^2+
    ((↑(92:ℕ):F)*(↑(1024:ℕ):F)+(↑(736:ℕ):F))*q^14*b*k1^4*k3*j2^2))+
    ((((↑(36:ℕ):F)*(↑(1024:ℕ):F)+(↑(576:ℕ):F))*q^12*l*k1^4*k3*j2^2+
    ((↑(221:ℕ):F)*(↑(1024:ℕ):F)+(↑(416:ℕ):F))*q^11*a*k1^2*k2*k3*j2^2)+
    (((↑(39:ℕ):F)*(↑(1024:ℕ):F)+(↑(80:ℕ):F))*q^15*j^2*a*k1^2*k2*k3*j2^2+
    (((↑(34:ℕ):F)*(↑(1024:ℕ):F)+(↑(800:ℕ):F))*q^15*b*k1^2*k2*k3*j2^2+
    ((↑(10:ℕ):F)*(↑(1024:ℕ):F)+(↑(944:ℕ):F))*q^13*l*k1^2*k2*k3*j2^2))))+
    ((((-(((↑(9:ℕ):F)*(↑(1024:ℕ):F)+(↑(864:ℕ):F))*q^12*a*k2^2*k3*j2^2))+
    ((↑(6:ℕ):F)*(↑(1024:ℕ):F)+(↑(432:ℕ):F))*q^16*j^2*a*k2^2*k3*j2^2)+
    (((↑(6:ℕ):F)*(↑(1024:ℕ):F)+(↑(96:ℕ):F))*q^16*b*k2^2*k3*j2^2+
    1008*q^14*l*k2^2*k3*j2^2))+
    (((-(3120*q^12*a*k1*k3^2*j2^2))+
    3696*q^16*j^2*a*k1*k3^2*j2^2)+
    (3360*q^16*b*k1*k3^2*j2^2+
    (1008*q^14*l*k1*k3^2*j2^2+
    ((↑(12:ℕ):F)*(↑(1024:ℕ):F)+(↑(928:ℕ):F))*q^11*a*k1^3*k4*j2^2)))))

theorem read_block2_8 : read55 h r block2_8 = raw_block2_8 (k h) (j h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[3] (k h)) (δ^[4] (k h)) (δ^[2] (j h)) := rfl

theorem rate_block2_8 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 k3 k4 j2 ε z : F}
    {ra rb rl rk2 rk3 rk4 rj2 rz : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hk2 : Reduces O (ε^2*z*k2) rk2)
    (hk3 : Reduces O (ε^3*z^2*k3) rk3)
    (hk4 : Reduces O (ε^4*z^3*k4) rk4)
    (hj2 : Reduces O (ε^2*z*j2) rj2)
    (hz : Reduces O z rz) :
    Reduces O (ε^11 * z^6 * raw_block2_8 q j a b l k1 k2 k3 k4 j2)
      (8928*rl*rk2^3*rj2^2*rz+63984*ra*rk3*rj2^2*rz^2+94944*rb*rk3*rj2^2*rz^2+37440*rl*rk3*rj2^2*rz^2+226720*ra*rk2*rk3*rj2^2*rz+35616*rb*rk2*rk3*rj2^2*rz+11184*rl*rk2*rk3*rj2^2*rz+(-(10080*ra*rk2^2*rk3*rj2^2))+6240*rb*rk2^2*rk3*rj2^2+1008*rl*rk2^2*rk3*rj2^2+(-(3120*ra*rk3^2*rj2^2))+3360*rb*rk3^2*rj2^2+1008*rl*rk3^2*rj2^2+13216*ra*rk4*rj2^2*rz) := by
  unfold raw_block2_8
  convert (((((((((((num57 O 8928).mul (hq.pow 13)).mul hl).mul hk1).mul (hk2.pow 3)).mul (hj2.pow 2)).mul hz).add
    (((((((num57 O 63984).mul (hq.pow 10)).mul ha).mul (hk1.pow 4)).mul hk3).mul (hj2.pow 2)).mul (hz.pow 2))).add
    (((((((((num57 O 109920).mul (hq.pow 14)).mul (hj.pow 2)).mul ha).mul (hk1.pow 4)).mul hk3).mul (hj2.pow 2)).mul (hz.pow 2)).add
    (((((((num57 O 94944).mul (hq.pow 14)).mul hb).mul (hk1.pow 4)).mul hk3).mul (hj2.pow 2)).mul (hz.pow 2)))).add
    (((((((((num57 O 37440).mul (hq.pow 12)).mul hl).mul (hk1.pow 4)).mul hk3).mul (hj2.pow 2)).mul (hz.pow 2)).add
    ((((((((num57 O 226720).mul (hq.pow 11)).mul ha).mul (hk1.pow 2)).mul hk2).mul hk3).mul (hj2.pow 2)).mul hz)).add
    ((((((((((num57 O 40016).mul (hq.pow 15)).mul (hj.pow 2)).mul ha).mul (hk1.pow 2)).mul hk2).mul hk3).mul (hj2.pow 2)).mul hz).add
    (((((((((num57 O 35616).mul (hq.pow 15)).mul hb).mul (hk1.pow 2)).mul hk2).mul hk3).mul (hj2.pow 2)).mul hz).add
    ((((((((num57 O 11184).mul (hq.pow 13)).mul hl).mul (hk1.pow 2)).mul hk2).mul hk3).mul (hj2.pow 2)).mul hz))))).add
    ((((((((((num57 O 10080).mul (hq.pow 12)).mul ha).mul (hk2.pow 2)).mul hk3).mul (hj2.pow 2)).neg).add
    (((((((num57 O 6576).mul (hq.pow 16)).mul (hj.pow 2)).mul ha).mul (hk2.pow 2)).mul hk3).mul (hj2.pow 2))).add
    (((((((num57 O 6240).mul (hq.pow 16)).mul hb).mul (hk2.pow 2)).mul hk3).mul (hj2.pow 2)).add
    ((((((num57 O 1008).mul (hq.pow 14)).mul hl).mul (hk2.pow 2)).mul hk3).mul (hj2.pow 2)))).add
    (((((((((num57 O 3120).mul (hq.pow 12)).mul ha).mul hk1).mul (hk3.pow 2)).mul (hj2.pow 2)).neg).add
    (((((((num57 O 3696).mul (hq.pow 16)).mul (hj.pow 2)).mul ha).mul hk1).mul (hk3.pow 2)).mul (hj2.pow 2))).add
    (((((((num57 O 3360).mul (hq.pow 16)).mul hb).mul hk1).mul (hk3.pow 2)).mul (hj2.pow 2)).add
    (((((((num57 O 1008).mul (hq.pow 14)).mul hl).mul hk1).mul (hk3.pow 2)).mul (hj2.pow 2)).add
    (((((((num57 O 13216).mul (hq.pow 11)).mul ha).mul (hk1.pow 3)).mul hk4).mul (hj2.pow 2)).mul hz)))))) using 1 <;> ring

noncomputable def raw_block2_9 {F : Type} [Field F] (q j a b l k1 k2 k3 k4 k5 j2 : F) : F :=
  ((((3552*q^15*j^2*a*k1^3*k4*j2^2+
    3120*q^15*b*k1^3*k4*j2^2)+
    (624*q^13*l*k1^3*k4*j2^2+
    (-(3296*q^12*a*k1*k2*k4*j2^2))))+
    ((((↑(5:ℕ):F)*(↑(1024:ℕ):F)+(↑(240:ℕ):F))*q^16*j^2*a*k1*k2*k4*j2^2+
    ((↑(4:ℕ):F)*(↑(1024:ℕ):F)+(↑(704:ℕ):F))*q^16*b*k1*k2*k4*j2^2)+
    (1680*q^14*l*k1*k2*k4*j2^2+
    (128*q^12*a*k1^2*k5*j2^2+
    832*q^16*j^2*a*k1^2*k5*j2^2))))+
    (((720*q^16*b*k1^2*k5*j2^2+
    336*q^14*l*k1^2*k5*j2^2)+
    (((↑(413:ℕ):F)*(↑(1024:ℕ):F)+(↑(992:ℕ):F))*q^14*j*a*k1^5*j2^3+
    ((↑(954:ℕ):F)*(↑(1024:ℕ):F)+(↑(816:ℕ):F))*q^15*j*a*k1^3*k2*j2^3))+
    ((((↑(120:ℕ):F)*(↑(1024:ℕ):F)+(↑(632:ℕ):F))*q^16*j*a*k1*k2^2*j2^3+
    ((↑(61:ℕ):F)*(↑(1024:ℕ):F)+(↑(0:ℕ):F))*q^16*j*a*k1^2*k3*j2^3)+
    (((↑(18:ℕ):F)*(↑(1024:ℕ):F)+(↑(504:ℕ):F))*q^17*j*a*k2*k3*j2^3+
    (((↑(6:ℕ):F)*(↑(1024:ℕ):F)+(↑(448:ℕ):F))*q^17*j*a*k1*k4*j2^3+
    ((↑(60:ℕ):F)*(↑(1024:ℕ):F)+(↑(416:ℕ):F))*q^16*a*k1^3*j2^4)))))

theorem read_block2_9 : read55 h r block2_9 = raw_block2_9 (k h) (j h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[3] (k h)) (δ^[4] (k h)) (δ^[5] (k h)) (δ^[2] (j h)) := rfl

theorem rate_block2_9 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 k3 k4 k5 j2 ε z : F}
    {ra rb rl rk2 rk3 rk4 rk5 rj2 rz : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hk2 : Reduces O (ε^2*z*k2) rk2)
    (hk3 : Reduces O (ε^3*z^2*k3) rk3)
    (hk4 : Reduces O (ε^4*z^3*k4) rk4)
    (hk5 : Reduces O (ε^5*z^4*k5) rk5)
    (hj2 : Reduces O (ε^2*z*j2) rj2)
    (hz : Reduces O z rz) :
    Reduces O (ε^11 * z^6 * raw_block2_9 q j a b l k1 k2 k3 k4 k5 j2)
      (3120*rb*rk4*rj2^2*rz+624*rl*rk4*rj2^2*rz+(-(3296*ra*rk2*rk4*rj2^2))+4800*rb*rk2*rk4*rj2^2+1680*rl*rk2*rk4*rj2^2+128*ra*rk5*rj2^2+720*rb*rk5*rj2^2+336*rl*rk5*rj2^2+61856*ra*rj2^4*rz^2) := by
  unfold raw_block2_9
  convert ((((((((((((num57 O 3552).mul (hq.pow 15)).mul (hj.pow 2)).mul ha).mul (hk1.pow 3)).mul hk4).mul (hj2.pow 2)).mul hz).add
    (((((((num57 O 3120).mul (hq.pow 15)).mul hb).mul (hk1.pow 3)).mul hk4).mul (hj2.pow 2)).mul hz)).add
    ((((((((num57 O 624).mul (hq.pow 13)).mul hl).mul (hk1.pow 3)).mul hk4).mul (hj2.pow 2)).mul hz).add
    ((((((((num57 O 3296).mul (hq.pow 12)).mul ha).mul hk1).mul hk2).mul hk4).mul (hj2.pow 2)).neg))).add
    ((((((((((num57 O 5360).mul (hq.pow 16)).mul (hj.pow 2)).mul ha).mul hk1).mul hk2).mul hk4).mul (hj2.pow 2)).add
    (((((((num57 O 4800).mul (hq.pow 16)).mul hb).mul hk1).mul hk2).mul hk4).mul (hj2.pow 2))).add
    ((((((((num57 O 1680).mul (hq.pow 14)).mul hl).mul hk1).mul hk2).mul hk4).mul (hj2.pow 2)).add
    (((((((num57 O 128).mul (hq.pow 12)).mul ha).mul (hk1.pow 2)).mul hk5).mul (hj2.pow 2)).add
    (((((((num57 O 832).mul (hq.pow 16)).mul (hj.pow 2)).mul ha).mul (hk1.pow 2)).mul hk5).mul (hj2.pow 2)))))).add
    (((((((((num57 O 720).mul (hq.pow 16)).mul hb).mul (hk1.pow 2)).mul hk5).mul (hj2.pow 2)).add
    ((((((num57 O 336).mul (hq.pow 14)).mul hl).mul (hk1.pow 2)).mul hk5).mul (hj2.pow 2))).add
    ((((((((num57 O 423904).mul (hq.pow 14)).mul hj).mul ha).mul (hk1.pow 5)).mul (hj2.pow 3)).mul (hz.pow 3)).add
    ((((((((num57 O 977712).mul (hq.pow 15)).mul hj).mul ha).mul (hk1.pow 3)).mul hk2).mul (hj2.pow 3)).mul (hz.pow 2)))).add
    ((((((((((num57 O 123512).mul (hq.pow 16)).mul hj).mul ha).mul hk1).mul (hk2.pow 2)).mul (hj2.pow 3)).mul hz).add
    ((((((((num57 O 62464).mul (hq.pow 16)).mul hj).mul ha).mul (hk1.pow 2)).mul hk3).mul (hj2.pow 3)).mul hz)).add
    ((((((((num57 O 18936).mul (hq.pow 17)).mul hj).mul ha).mul hk2).mul hk3).mul (hj2.pow 3)).add
    ((((((((num57 O 6592).mul (hq.pow 17)).mul hj).mul ha).mul hk1).mul hk4).mul (hj2.pow 3)).add
    ((((((num57 O 61856).mul (hq.pow 16)).mul ha).mul (hk1.pow 3)).mul (hj2.pow 4)).mul (hz.pow 2))))))) using 1 <;> ring

noncomputable def raw_block2_10 {F : Type} [Field F] (q j a b l k1 k2 k3 j2 j3 : F) : F :=
  ((((((↑(19:ℕ):F)*(↑(1024:ℕ):F)+(↑(232:ℕ):F))*q^20*j^2*a*k1^3*j2^4+
    ((↑(16:ℕ):F)*(↑(1024:ℕ):F)+(↑(128:ℕ):F))*q^20*b*k1^3*j2^4)+
    (((↑(7:ℕ):F)*(↑(1024:ℕ):F)+(↑(680:ℕ):F))*q^18*l*k1^3*j2^4+
    ((↑(23:ℕ):F)*(↑(1024:ℕ):F)+(↑(40:ℕ):F))*q^17*a*k1*k2*j2^4))+
    ((((↑(8:ℕ):F)*(↑(1024:ℕ):F)+(↑(64:ℕ):F))*q^21*j^2*a*k1*k2*j2^4+
    ((↑(7:ℕ):F)*(↑(1024:ℕ):F)+(↑(248:ℕ):F))*q^21*b*k1*k2*j2^4)+
    (2520*q^19*l*k1*k2*j2^4+
    ((-(1656*q^18*a*k3*j2^4))+
    168*q^22*j^2*a*k3*j2^4))))+
    (((168*q^22*b*k3*j2^4+
    ((↑(17:ℕ):F)*(↑(1024:ℕ):F)+(↑(968:ℕ):F))*q^22*j*a*k1*j2^5)+
    (((↑(137:ℕ):F)*(↑(1024:ℕ):F)+(↑(32:ℕ):F))*q^7*j*a*k1^8*j3+
    (-(((↑(703:ℕ):F)*(↑(1024:ℕ):F)+(↑(256:ℕ):F))*q^8*j*a*k1^6*k2*j3))))+
    ((((↑(1089:ℕ):F)*(↑(1024:ℕ):F)+(↑(384:ℕ):F))*q^9*j*a*k1^4*k2^2*j3+
    (-(((↑(499:ℕ):F)*(↑(1024:ℕ):F)+(↑(976:ℕ):F))*q^10*j*a*k1^2*k2^3*j3)))+
    (((↑(7:ℕ):F)*(↑(1024:ℕ):F)+(↑(896:ℕ):F))*q^11*j*a*k2^4*j3+
    (((↑(202:ℕ):F)*(↑(1024:ℕ):F)+(↑(800:ℕ):F))*q^9*j*a*k1^5*k3*j3+
    (-(((↑(475:ℕ):F)*(↑(1024:ℕ):F)+(↑(608:ℕ):F))*q^10*j*a*k1^3*k2*k3*j3)))))))

theorem read_block2_10 : read55 h r block2_10 = raw_block2_10 (k h) (j h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[3] (k h)) (δ^[2] (j h)) (δ^[3] (j h)) := rfl

theorem rate_block2_10 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 k3 j2 j3 ε z : F}
    {ra rb rl rk2 rk3 rj2 rj3 rz : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hk2 : Reduces O (ε^2*z*k2) rk2)
    (hk3 : Reduces O (ε^3*z^2*k3) rk3)
    (hj2 : Reduces O (ε^2*z*j2) rj2)
    (hj3 : Reduces O (ε^3*z^2*j3) rj3)
    (hz : Reduces O z rz) :
    Reduces O (ε^11 * z^6 * raw_block2_10 q j a b l k1 k2 k3 j2 j3)
      (16512*rb*rj2^4*rz^2+7848*rl*rj2^4*rz^2+23592*ra*rk2*rj2^4*rz+7416*rb*rk2*rj2^4*rz+2520*rl*rk2*rj2^4*rz+(-(1656*ra*rk3*rj2^4))+168*rb*rk3*rj2^4) := by
  unfold raw_block2_10
  convert (((((((((((num57 O 19688).mul (hq.pow 20)).mul (hj.pow 2)).mul ha).mul (hk1.pow 3)).mul (hj2.pow 4)).mul (hz.pow 2)).add
    ((((((num57 O 16512).mul (hq.pow 20)).mul hb).mul (hk1.pow 3)).mul (hj2.pow 4)).mul (hz.pow 2))).add
    (((((((num57 O 7848).mul (hq.pow 18)).mul hl).mul (hk1.pow 3)).mul (hj2.pow 4)).mul (hz.pow 2)).add
    (((((((num57 O 23592).mul (hq.pow 17)).mul ha).mul hk1).mul hk2).mul (hj2.pow 4)).mul hz))).add
    ((((((((((num57 O 8256).mul (hq.pow 21)).mul (hj.pow 2)).mul ha).mul hk1).mul hk2).mul (hj2.pow 4)).mul hz).add
    (((((((num57 O 7416).mul (hq.pow 21)).mul hb).mul hk1).mul hk2).mul (hj2.pow 4)).mul hz)).add
    ((((((((num57 O 2520).mul (hq.pow 19)).mul hl).mul hk1).mul hk2).mul (hj2.pow 4)).mul hz).add
    (((((((num57 O 1656).mul (hq.pow 18)).mul ha).mul hk3).mul (hj2.pow 4)).neg).add
    ((((((num57 O 168).mul (hq.pow 22)).mul (hj.pow 2)).mul ha).mul hk3).mul (hj2.pow 4)))))).add
    ((((((((num57 O 168).mul (hq.pow 22)).mul hb).mul hk3).mul (hj2.pow 4)).add
    (((((((num57 O 18376).mul (hq.pow 22)).mul hj).mul ha).mul hk1).mul (hj2.pow 5)).mul hz)).add
    ((((((((num57 O 140320).mul (hq.pow 7)).mul hj).mul ha).mul (hk1.pow 8)).mul hj3).mul (hz.pow 4)).add
    (((((((((num57 O 720128).mul (hq.pow 8)).mul hj).mul ha).mul (hk1.pow 6)).mul hk2).mul hj3).mul (hz.pow 3)).neg))).add
    ((((((((((num57 O 1115520).mul (hq.pow 9)).mul hj).mul ha).mul (hk1.pow 4)).mul (hk2.pow 2)).mul hj3).mul (hz.pow 2)).add
    (((((((((num57 O 511952).mul (hq.pow 10)).mul hj).mul ha).mul (hk1.pow 2)).mul (hk2.pow 3)).mul hj3).mul hz).neg)).add
    (((((((num57 O 8064).mul (hq.pow 11)).mul hj).mul ha).mul (hk2.pow 4)).mul hj3).add
    (((((((((num57 O 207648).mul (hq.pow 9)).mul hj).mul ha).mul (hk1.pow 5)).mul hk3).mul hj3).mul (hz.pow 2)).add
    ((((((((((num57 O 487008).mul (hq.pow 10)).mul hj).mul ha).mul (hk1.pow 3)).mul hk2).mul hk3).mul hj3).mul hz).neg)))))) using 1 <;> ring

noncomputable def raw_block2_11 {F : Type} [Field F] (q j a b l k1 k2 k3 k4 k5 j2 j3 : F) : F :=
  ((((((↑(77:ℕ):F)*(↑(1024:ℕ):F)+(↑(928:ℕ):F))*q^11*j*a*k1*k2^2*k3*j3+
    ((↑(21:ℕ):F)*(↑(1024:ℕ):F)+(↑(912:ℕ):F))*q^11*j*a*k1^2*k3^2*j3)+
    ((-(((↑(37:ℕ):F)*(↑(1024:ℕ):F)+(↑(400:ℕ):F))*q^10*j*a*k1^4*k4*j3))+
    ((↑(39:ℕ):F)*(↑(1024:ℕ):F)+(↑(656:ℕ):F))*q^11*j*a*k1^2*k2*k4*j3))+
    ((((↑(4:ℕ):F)*(↑(1024:ℕ):F)+(↑(704:ℕ):F))*q^11*j*a*k1^3*k5*j3+
    (-(((↑(55:ℕ):F)*(↑(1024:ℕ):F)+(↑(800:ℕ):F))*q^9*a*k1^6*j2*j3)))+
    (((↑(65:ℕ):F)*(↑(1024:ℕ):F)+(↑(592:ℕ):F))*q^13*j^2*a*k1^6*j2*j3+
    (((↑(53:ℕ):F)*(↑(1024:ℕ):F)+(↑(736:ℕ):F))*q^13*b*k1^6*j2*j3+
    1440*q^11*l*k1^6*j2*j3))))+
    (((((↑(205:ℕ):F)*(↑(1024:ℕ):F)+(↑(656:ℕ):F))*q^10*a*k1^4*k2*j2*j3+
    ((↑(407:ℕ):F)*(↑(1024:ℕ):F)+(↑(64:ℕ):F))*q^14*j^2*a*k1^4*k2*j2*j3)+
    (((↑(347:ℕ):F)*(↑(1024:ℕ):F)+(↑(928:ℕ):F))*q^14*b*k1^4*k2*j2*j3+
    ((↑(108:ℕ):F)*(↑(1024:ℕ):F)+(↑(288:ℕ):F))*q^12*l*k1^4*k2*j2*j3))+
    ((((↑(359:ℕ):F)*(↑(1024:ℕ):F)+(↑(496:ℕ):F))*q^11*a*k1^2*k2^2*j2*j3+
    ((↑(155:ℕ):F)*(↑(1024:ℕ):F)+(↑(88:ℕ):F))*q^15*j^2*a*k1^2*k2^2*j2*j3)+
    (((↑(134:ℕ):F)*(↑(1024:ℕ):F)+(↑(736:ℕ):F))*q^15*b*k1^2*k2^2*j2*j3+
    (((↑(54:ℕ):F)*(↑(1024:ℕ):F)+(↑(504:ℕ):F))*q^13*l*k1^2*k2^2*j2*j3+
    576*q^12*a*k2^3*j2*j3)))))

theorem read_block2_11 : read55 h r block2_11 = raw_block2_11 (k h) (j h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[3] (k h)) (δ^[4] (k h)) (δ^[5] (k h)) (δ^[2] (j h)) (δ^[3] (j h)) := rfl

theorem rate_block2_11 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 k3 k4 k5 j2 j3 ε z : F}
    {ra rb rl rk2 rk3 rk4 rk5 rj2 rj3 rz : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hk2 : Reduces O (ε^2*z*k2) rk2)
    (hk3 : Reduces O (ε^3*z^2*k3) rk3)
    (hk4 : Reduces O (ε^4*z^3*k4) rk4)
    (hk5 : Reduces O (ε^5*z^4*k5) rk5)
    (hj2 : Reduces O (ε^2*z*j2) rj2)
    (hj3 : Reduces O (ε^3*z^2*j3) rj3)
    (hz : Reduces O z rz) :
    Reduces O (ε^11 * z^6 * raw_block2_11 q j a b l k1 k2 k3 k4 k5 j2 j3)
      ((-(57120*ra*rj2*rj3*rz^3))+55008*rb*rj2*rj3*rz^3+1440*rl*rj2*rj3*rz^3+210576*ra*rk2*rj2*rj3*rz^2+356256*rb*rk2*rj2*rj3*rz^2+110880*rl*rk2*rj2*rj3*rz^2+368112*ra*rk2^2*rj2*rj3*rz+137952*rb*rk2^2*rj2*rj3*rz+55800*rl*rk2^2*rj2*rj3*rz+576*ra*rk2^3*rj2*rj3) := by
  unfold raw_block2_11
  convert ((((((((((((num57 O 79776).mul (hq.pow 11)).mul hj).mul ha).mul hk1).mul (hk2.pow 2)).mul hk3).mul hj3).add
    (((((((num57 O 22416).mul (hq.pow 11)).mul hj).mul ha).mul (hk1.pow 2)).mul (hk3.pow 2)).mul hj3)).add
    ((((((((((num57 O 38288).mul (hq.pow 10)).mul hj).mul ha).mul (hk1.pow 4)).mul hk4).mul hj3).mul hz).neg).add
    ((((((((num57 O 40592).mul (hq.pow 11)).mul hj).mul ha).mul (hk1.pow 2)).mul hk2).mul hk4).mul hj3))).add
    (((((((((num57 O 4800).mul (hq.pow 11)).mul hj).mul ha).mul (hk1.pow 3)).mul hk5).mul hj3).add
    ((((((((num57 O 57120).mul (hq.pow 9)).mul ha).mul (hk1.pow 6)).mul hj2).mul hj3).mul (hz.pow 3)).neg)).add
    (((((((((num57 O 67152).mul (hq.pow 13)).mul (hj.pow 2)).mul ha).mul (hk1.pow 6)).mul hj2).mul hj3).mul (hz.pow 3)).add
    ((((((((num57 O 55008).mul (hq.pow 13)).mul hb).mul (hk1.pow 6)).mul hj2).mul hj3).mul (hz.pow 3)).add
    (((((((num57 O 1440).mul (hq.pow 11)).mul hl).mul (hk1.pow 6)).mul hj2).mul hj3).mul (hz.pow 3)))))).add
    (((((((((((num57 O 210576).mul (hq.pow 10)).mul ha).mul (hk1.pow 4)).mul hk2).mul hj2).mul hj3).mul (hz.pow 2)).add
    (((((((((num57 O 416832).mul (hq.pow 14)).mul (hj.pow 2)).mul ha).mul (hk1.pow 4)).mul hk2).mul hj2).mul hj3).mul (hz.pow 2))).add
    (((((((((num57 O 356256).mul (hq.pow 14)).mul hb).mul (hk1.pow 4)).mul hk2).mul hj2).mul hj3).mul (hz.pow 2)).add
    ((((((((num57 O 110880).mul (hq.pow 12)).mul hl).mul (hk1.pow 4)).mul hk2).mul hj2).mul hj3).mul (hz.pow 2)))).add
    ((((((((((num57 O 368112).mul (hq.pow 11)).mul ha).mul (hk1.pow 2)).mul (hk2.pow 2)).mul hj2).mul hj3).mul hz).add
    (((((((((num57 O 158808).mul (hq.pow 15)).mul (hj.pow 2)).mul ha).mul (hk1.pow 2)).mul (hk2.pow 2)).mul hj2).mul hj3).mul hz)).add
    (((((((((num57 O 137952).mul (hq.pow 15)).mul hb).mul (hk1.pow 2)).mul (hk2.pow 2)).mul hj2).mul hj3).mul hz).add
    (((((((((num57 O 55800).mul (hq.pow 13)).mul hl).mul (hk1.pow 2)).mul (hk2.pow 2)).mul hj2).mul hj3).mul hz).add
    ((((((num57 O 576).mul (hq.pow 12)).mul ha).mul (hk2.pow 3)).mul hj2).mul hj3)))))) using 1 <;> ring

noncomputable def raw_block2_12 {F : Type} [Field F] (q j a b l k1 k2 k3 k4 j2 j3 : F) : F :=
  ((((((↑(5:ℕ):F)*(↑(1024:ℕ):F)+(↑(112:ℕ):F))*q^16*j^2*a*k2^3*j2*j3+
    ((↑(4:ℕ):F)*(↑(1024:ℕ):F)+(↑(800:ℕ):F))*q^16*b*k2^3*j2*j3)+
    (1008*q^14*l*k2^3*j2*j3+
    ((↑(94:ℕ):F)*(↑(1024:ℕ):F)+(↑(32:ℕ):F))*q^11*a*k1^3*k3*j2*j3))+
    ((((↑(47:ℕ):F)*(↑(1024:ℕ):F)+(↑(400:ℕ):F))*q^15*j^2*a*k1^3*k3*j2*j3+
    ((↑(41:ℕ):F)*(↑(1024:ℕ):F)+(↑(64:ℕ):F))*q^15*b*k1^3*k3*j2*j3)+
    (((↑(16:ℕ):F)*(↑(1024:ℕ):F)+(↑(464:ℕ):F))*q^13*l*k1^3*k3*j2*j3+
    (((↑(4:ℕ):F)*(↑(1024:ℕ):F)+(↑(824:ℕ):F))*q^12*a*k1*k2*k3*j2*j3+
    ((↑(15:ℕ):F)*(↑(1024:ℕ):F)+(↑(480:ℕ):F))*q^16*j^2*a*k1*k2*k3*j2*j3))))+
    (((((↑(14:ℕ):F)*(↑(1024:ℕ):F)+(↑(64:ℕ):F))*q^16*b*k1*k2*k3*j2*j3+
    ((↑(4:ℕ):F)*(↑(1024:ℕ):F)+(↑(224:ℕ):F))*q^14*l*k1*k2*k3*j2*j3)+
    (264*q^12*a*k1^2*k4*j2*j3+
    2616*q^16*j^2*a*k1^2*k4*j2*j3))+
    ((2304*q^16*b*k1^2*k4*j2*j3+
    936*q^14*l*k1^2*k4*j2*j3)+
    (((↑(563:ℕ):F)*(↑(1024:ℕ):F)+(↑(944:ℕ):F))*q^15*j*a*k1^4*j2^2*j3+
    (((↑(454:ℕ):F)*(↑(1024:ℕ):F)+(↑(64:ℕ):F))*q^16*j*a*k1^2*k2*j2^2*j3+
    ((↑(22:ℕ):F)*(↑(1024:ℕ):F)+(↑(440:ℕ):F))*q^17*j*a*k2^2*j2^2*j3)))))

theorem read_block2_12 : read55 h r block2_12 = raw_block2_12 (k h) (j h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[3] (k h)) (δ^[4] (k h)) (δ^[2] (j h)) (δ^[3] (j h)) := rfl

theorem rate_block2_12 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 k3 k4 j2 j3 ε z : F}
    {ra rb rl rk2 rk3 rk4 rj2 rj3 rz : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hk2 : Reduces O (ε^2*z*k2) rk2)
    (hk3 : Reduces O (ε^3*z^2*k3) rk3)
    (hk4 : Reduces O (ε^4*z^3*k4) rk4)
    (hj2 : Reduces O (ε^2*z*j2) rj2)
    (hj3 : Reduces O (ε^3*z^2*j3) rj3)
    (hz : Reduces O z rz) :
    Reduces O (ε^11 * z^6 * raw_block2_12 q j a b l k1 k2 k3 k4 j2 j3)
      (4896*rb*rk2^3*rj2*rj3+1008*rl*rk2^3*rj2*rj3+96288*ra*rk3*rj2*rj3*rz+42048*rb*rk3*rj2*rj3*rz+16848*rl*rk3*rj2*rj3*rz+4920*ra*rk2*rk3*rj2*rj3+14400*rb*rk2*rk3*rj2*rj3+4320*rl*rk2*rk3*rj2*rj3+264*ra*rk4*rj2*rj3+2304*rb*rk4*rj2*rj3+936*rl*rk4*rj2*rj3) := by
  unfold raw_block2_12
  convert (((((((((((num57 O 5232).mul (hq.pow 16)).mul (hj.pow 2)).mul ha).mul (hk2.pow 3)).mul hj2).mul hj3).add
    ((((((num57 O 4896).mul (hq.pow 16)).mul hb).mul (hk2.pow 3)).mul hj2).mul hj3)).add
    (((((((num57 O 1008).mul (hq.pow 14)).mul hl).mul (hk2.pow 3)).mul hj2).mul hj3).add
    ((((((((num57 O 96288).mul (hq.pow 11)).mul ha).mul (hk1.pow 3)).mul hk3).mul hj2).mul hj3).mul hz))).add
    (((((((((((num57 O 48528).mul (hq.pow 15)).mul (hj.pow 2)).mul ha).mul (hk1.pow 3)).mul hk3).mul hj2).mul hj3).mul hz).add
    ((((((((num57 O 42048).mul (hq.pow 15)).mul hb).mul (hk1.pow 3)).mul hk3).mul hj2).mul hj3).mul hz)).add
    (((((((((num57 O 16848).mul (hq.pow 13)).mul hl).mul (hk1.pow 3)).mul hk3).mul hj2).mul hj3).mul hz).add
    (((((((((num57 O 4920).mul (hq.pow 12)).mul ha).mul hk1).mul hk2).mul hk3).mul hj2).mul hj3).add
    (((((((((num57 O 15840).mul (hq.pow 16)).mul (hj.pow 2)).mul ha).mul hk1).mul hk2).mul hk3).mul hj2).mul hj3))))).add
    (((((((((((num57 O 14400).mul (hq.pow 16)).mul hb).mul hk1).mul hk2).mul hk3).mul hj2).mul hj3).add
    ((((((((num57 O 4320).mul (hq.pow 14)).mul hl).mul hk1).mul hk2).mul hk3).mul hj2).mul hj3)).add
    ((((((((num57 O 264).mul (hq.pow 12)).mul ha).mul (hk1.pow 2)).mul hk4).mul hj2).mul hj3).add
    ((((((((num57 O 2616).mul (hq.pow 16)).mul (hj.pow 2)).mul ha).mul (hk1.pow 2)).mul hk4).mul hj2).mul hj3))).add
    (((((((((num57 O 2304).mul (hq.pow 16)).mul hb).mul (hk1.pow 2)).mul hk4).mul hj2).mul hj3).add
    (((((((num57 O 936).mul (hq.pow 14)).mul hl).mul (hk1.pow 2)).mul hk4).mul hj2).mul hj3)).add
    (((((((((num57 O 577456).mul (hq.pow 15)).mul hj).mul ha).mul (hk1.pow 4)).mul (hj2.pow 2)).mul hj3).mul (hz.pow 2)).add
    ((((((((((num57 O 464960).mul (hq.pow 16)).mul hj).mul ha).mul (hk1.pow 2)).mul hk2).mul (hj2.pow 2)).mul hj3).mul hz).add
    (((((((num57 O 22968).mul (hq.pow 17)).mul hj).mul ha).mul (hk2.pow 2)).mul (hj2.pow 2)).mul hj3)))))) using 1 <;> ring

noncomputable def raw_block2_13 {F : Type} [Field F] (q j a b l k1 k2 k3 j2 j3 : F) : F :=
  ((((((↑(22:ℕ):F)*(↑(1024:ℕ):F)+(↑(824:ℕ):F))*q^17*j*a*k1*k3*j2^2*j3+
    ((↑(41:ℕ):F)*(↑(1024:ℕ):F)+(↑(244:ℕ):F))*q^17*a*k1^2*j2^3*j3)+
    (((↑(13:ℕ):F)*(↑(1024:ℕ):F)+(↑(332:ℕ):F))*q^21*j^2*a*k1^2*j2^3*j3+
    ((↑(11:ℕ):F)*(↑(1024:ℕ):F)+(↑(328:ℕ):F))*q^21*b*k1^2*j2^3*j3))+
    ((((↑(5:ℕ):F)*(↑(1024:ℕ):F)+(↑(532:ℕ):F))*q^19*l*k1^2*j2^3*j3+
    (-(720*q^18*a*k2*j2^3*j3)))+
    (1308*q^22*j^2*a*k2*j2^3*j3+
    (1224*q^22*b*k2*j2^3*j3+
    252*q^20*l*k2*j2^3*j3))))+
    (((((↑(5:ℕ):F)*(↑(1024:ℕ):F)+(↑(118:ℕ):F))*q^23*j*a*j2^4*j3+
    ((↑(11:ℕ):F)*(↑(1024:ℕ):F)+(↑(832:ℕ):F))*q^10*a*k1^5*j3^2)+
    (((↑(30:ℕ):F)*(↑(1024:ℕ):F)+(↑(624:ℕ):F))*q^14*j^2*a*k1^5*j3^2+
    ((↑(25:ℕ):F)*(↑(1024:ℕ):F)+(↑(896:ℕ):F))*q^14*b*k1^5*j3^2))+
    ((((↑(7:ℕ):F)*(↑(1024:ℕ):F)+(↑(32:ℕ):F))*q^12*l*k1^5*j3^2+
    ((↑(88:ℕ):F)*(↑(1024:ℕ):F)+(↑(944:ℕ):F))*q^11*a*k1^3*k2*j3^2)+
    (((↑(52:ℕ):F)*(↑(1024:ℕ):F)+(↑(392:ℕ):F))*q^15*j^2*a*k1^3*k2*j3^2+
    (((↑(45:ℕ):F)*(↑(1024:ℕ):F)+(↑(0:ℕ):F))*q^15*b*k1^3*k2*j3^2+
    ((↑(18:ℕ):F)*(↑(1024:ℕ):F)+(↑(72:ℕ):F))*q^13*l*k1^3*k2*j3^2)))))

theorem read_block2_13 : read55 h r block2_13 = raw_block2_13 (k h) (j h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[3] (k h)) (δ^[2] (j h)) (δ^[3] (j h)) := rfl

theorem rate_block2_13 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 k3 j2 j3 ε z : F}
    {ra rb rl rk2 rk3 rj2 rj3 rz : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hk2 : Reduces O (ε^2*z*k2) rk2)
    (hk3 : Reduces O (ε^3*z^2*k3) rk3)
    (hj2 : Reduces O (ε^2*z*j2) rj2)
    (hj3 : Reduces O (ε^3*z^2*j3) rj3)
    (hz : Reduces O z rz) :
    Reduces O (ε^11 * z^6 * raw_block2_13 q j a b l k1 k2 k3 j2 j3)
      (42228*ra*rj2^3*rj3*rz+11592*rb*rj2^3*rj3*rz+5652*rl*rj2^3*rj3*rz+(-(720*ra*rk2*rj2^3*rj3))+1224*rb*rk2*rj2^3*rj3+252*rl*rk2*rj2^3*rj3+12096*ra*rj3^2*rz^2+26496*rb*rj3^2*rz^2+7200*rl*rj3^2*rz^2+91056*ra*rk2*rj3^2*rz+46080*rb*rk2*rj3^2*rz+18504*rl*rk2*rj3^2*rz) := by
  unfold raw_block2_13
  convert ((((((((((((num57 O 23352).mul (hq.pow 17)).mul hj).mul ha).mul hk1).mul hk3).mul (hj2.pow 2)).mul hj3).add
    (((((((num57 O 42228).mul (hq.pow 17)).mul ha).mul (hk1.pow 2)).mul (hj2.pow 3)).mul hj3).mul hz)).add
    (((((((((num57 O 13644).mul (hq.pow 21)).mul (hj.pow 2)).mul ha).mul (hk1.pow 2)).mul (hj2.pow 3)).mul hj3).mul hz).add
    (((((((num57 O 11592).mul (hq.pow 21)).mul hb).mul (hk1.pow 2)).mul (hj2.pow 3)).mul hj3).mul hz))).add
    (((((((((num57 O 5652).mul (hq.pow 19)).mul hl).mul (hk1.pow 2)).mul (hj2.pow 3)).mul hj3).mul hz).add
    (((((((num57 O 720).mul (hq.pow 18)).mul ha).mul hk2).mul (hj2.pow 3)).mul hj3).neg)).add
    ((((((((num57 O 1308).mul (hq.pow 22)).mul (hj.pow 2)).mul ha).mul hk2).mul (hj2.pow 3)).mul hj3).add
    (((((((num57 O 1224).mul (hq.pow 22)).mul hb).mul hk2).mul (hj2.pow 3)).mul hj3).add
    ((((((num57 O 252).mul (hq.pow 20)).mul hl).mul hk2).mul (hj2.pow 3)).mul hj3))))).add
    (((((((((num57 O 5238).mul (hq.pow 23)).mul hj).mul ha).mul (hj2.pow 4)).mul hj3).add
    ((((((num57 O 12096).mul (hq.pow 10)).mul ha).mul (hk1.pow 5)).mul (hj3.pow 2)).mul (hz.pow 2))).add
    ((((((((num57 O 31344).mul (hq.pow 14)).mul (hj.pow 2)).mul ha).mul (hk1.pow 5)).mul (hj3.pow 2)).mul (hz.pow 2)).add
    ((((((num57 O 26496).mul (hq.pow 14)).mul hb).mul (hk1.pow 5)).mul (hj3.pow 2)).mul (hz.pow 2)))).add
    ((((((((num57 O 7200).mul (hq.pow 12)).mul hl).mul (hk1.pow 5)).mul (hj3.pow 2)).mul (hz.pow 2)).add
    (((((((num57 O 91056).mul (hq.pow 11)).mul ha).mul (hk1.pow 3)).mul hk2).mul (hj3.pow 2)).mul hz)).add
    (((((((((num57 O 53640).mul (hq.pow 15)).mul (hj.pow 2)).mul ha).mul (hk1.pow 3)).mul hk2).mul (hj3.pow 2)).mul hz).add
    ((((((((num57 O 46080).mul (hq.pow 15)).mul hb).mul (hk1.pow 3)).mul hk2).mul (hj3.pow 2)).mul hz).add
    (((((((num57 O 18504).mul (hq.pow 13)).mul hl).mul (hk1.pow 3)).mul hk2).mul (hj3.pow 2)).mul hz)))))) using 1 <;> ring

noncomputable def raw_block2_14 {F : Type} [Field F] (q j a b l k1 k2 k3 j2 j3 j4 : F) : F :=
  ((((((↑(6:ℕ):F)*(↑(1024:ℕ):F)+(↑(408:ℕ):F))*q^12*a*k1*k2^2*j3^2+
    ((↑(6:ℕ):F)*(↑(1024:ℕ):F)+(↑(1008:ℕ):F))*q^16*j^2*a*k1*k2^2*j3^2)+
    (((↑(6:ℕ):F)*(↑(1024:ℕ):F)+(↑(192:ℕ):F))*q^16*b*k1*k2^2*j3^2+
    2448*q^14*l*k1*k2^2*j3^2))+
    ((1896*q^12*a*k1^2*k3*j3^2+
    3288*q^16*j^2*a*k1^2*k3*j3^2)+
    (2880*q^16*b*k1^2*k3*j3^2+
    (1224*q^14*l*k1^2*k3*j3^2+
    ((↑(116:ℕ):F)*(↑(1024:ℕ):F)+(↑(208:ℕ):F))*q^16*j*a*k1^3*j2*j3^2))))+
    (((((↑(33:ℕ):F)*(↑(1024:ℕ):F)+(↑(192:ℕ):F))*q^17*j*a*k1*k2*j2*j3^2+
    3384*q^18*a*k1*j2^2*j3^2)+
    (1344*q^22*j^2*a*k1*j2^2*j3^2+
    1152*q^22*b*k1*j2^2*j3^2))+
    ((576*q^20*l*k1*j2^2*j3^2+
    3420*q^17*j*a*k1^2*j3^3)+
    ((-(((↑(29:ℕ):F)*(↑(1024:ℕ):F)+(↑(224:ℕ):F))*q^8*j*a*k1^7*j4))+
    (((↑(115:ℕ):F)*(↑(1024:ℕ):F)+(↑(48:ℕ):F))*q^9*j*a*k1^5*k2*j4+
    (-(((↑(122:ℕ):F)*(↑(1024:ℕ):F)+(↑(528:ℕ):F))*q^10*j*a*k1^3*k2^2*j4)))))))

theorem read_block2_14 : read55 h r block2_14 = raw_block2_14 (k h) (j h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[3] (k h)) (δ^[2] (j h)) (δ^[3] (j h)) (δ^[4] (j h)) := rfl

theorem rate_block2_14 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 k3 j2 j3 j4 ε z : F}
    {ra rb rl rk2 rk3 rj2 rj3 rj4 rz : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hk2 : Reduces O (ε^2*z*k2) rk2)
    (hk3 : Reduces O (ε^3*z^2*k3) rk3)
    (hj2 : Reduces O (ε^2*z*j2) rj2)
    (hj3 : Reduces O (ε^3*z^2*j3) rj3)
    (hj4 : Reduces O (ε^4*z^3*j4) rj4)
    (hz : Reduces O z rz) :
    Reduces O (ε^11 * z^6 * raw_block2_14 q j a b l k1 k2 k3 j2 j3 j4)
      (6552*ra*rk2^2*rj3^2+6336*rb*rk2^2*rj3^2+2448*rl*rk2^2*rj3^2+1896*ra*rk3*rj3^2+2880*rb*rk3*rj3^2+1224*rl*rk3*rj3^2+3384*ra*rj2^2*rj3^2+1152*rb*rj2^2*rj3^2+576*rl*rj2^2*rj3^2) := by
  unfold raw_block2_14
  convert ((((((((((num57 O 6552).mul (hq.pow 12)).mul ha).mul hk1).mul (hk2.pow 2)).mul (hj3.pow 2)).add
    (((((((num57 O 7152).mul (hq.pow 16)).mul (hj.pow 2)).mul ha).mul hk1).mul (hk2.pow 2)).mul (hj3.pow 2))).add
    (((((((num57 O 6336).mul (hq.pow 16)).mul hb).mul hk1).mul (hk2.pow 2)).mul (hj3.pow 2)).add
    ((((((num57 O 2448).mul (hq.pow 14)).mul hl).mul hk1).mul (hk2.pow 2)).mul (hj3.pow 2)))).add
    ((((((((num57 O 1896).mul (hq.pow 12)).mul ha).mul (hk1.pow 2)).mul hk3).mul (hj3.pow 2)).add
    (((((((num57 O 3288).mul (hq.pow 16)).mul (hj.pow 2)).mul ha).mul (hk1.pow 2)).mul hk3).mul (hj3.pow 2))).add
    (((((((num57 O 2880).mul (hq.pow 16)).mul hb).mul (hk1.pow 2)).mul hk3).mul (hj3.pow 2)).add
    (((((((num57 O 1224).mul (hq.pow 14)).mul hl).mul (hk1.pow 2)).mul hk3).mul (hj3.pow 2)).add
    ((((((((num57 O 118992).mul (hq.pow 16)).mul hj).mul ha).mul (hk1.pow 3)).mul hj2).mul (hj3.pow 2)).mul hz))))).add
    (((((((((((num57 O 33984).mul (hq.pow 17)).mul hj).mul ha).mul hk1).mul hk2).mul hj2).mul (hj3.pow 2)).add
    ((((((num57 O 3384).mul (hq.pow 18)).mul ha).mul hk1).mul (hj2.pow 2)).mul (hj3.pow 2))).add
    ((((((((num57 O 1344).mul (hq.pow 22)).mul (hj.pow 2)).mul ha).mul hk1).mul (hj2.pow 2)).mul (hj3.pow 2)).add
    ((((((num57 O 1152).mul (hq.pow 22)).mul hb).mul hk1).mul (hj2.pow 2)).mul (hj3.pow 2)))).add
    ((((((((num57 O 576).mul (hq.pow 20)).mul hl).mul hk1).mul (hj2.pow 2)).mul (hj3.pow 2)).add
    ((((((num57 O 3420).mul (hq.pow 17)).mul hj).mul ha).mul (hk1.pow 2)).mul (hj3.pow 3))).add
    (((((((((num57 O 29920).mul (hq.pow 8)).mul hj).mul ha).mul (hk1.pow 7)).mul hj4).mul (hz.pow 3)).neg).add
    (((((((((num57 O 117808).mul (hq.pow 9)).mul hj).mul ha).mul (hk1.pow 5)).mul hk2).mul hj4).mul (hz.pow 2)).add
    (((((((((num57 O 125456).mul (hq.pow 10)).mul hj).mul ha).mul (hk1.pow 3)).mul (hk2.pow 2)).mul hj4).mul hz).neg)))))) using 1 <;> ring

noncomputable def raw_block2_15 {F : Type} [Field F] (q j a b l k1 k2 k3 k4 j2 j4 : F) : F :=
  ((((2304*q^11*j*a*k1*k2^3*j4+
    (-(((↑(29:ℕ):F)*(↑(1024:ℕ):F)+(↑(112:ℕ):F))*q^10*j*a*k1^4*k3*j4)))+
    (((↑(9:ℕ):F)*(↑(1024:ℕ):F)+(↑(432:ℕ):F))*q^11*j*a*k1^2*k2*k3*j4+
    2432*q^11*j*a*k1^3*k4*j4))+
    ((((↑(16:ℕ):F)*(↑(1024:ℕ):F)+(↑(240:ℕ):F))*q^10*a*k1^5*j2*j4+
    ((↑(40:ℕ):F)*(↑(1024:ℕ):F)+(↑(832:ℕ):F))*q^14*j^2*a*k1^5*j2*j4)+
    (((↑(34:ℕ):F)*(↑(1024:ℕ):F)+(↑(512:ℕ):F))*q^14*b*k1^5*j2*j4+
    (((↑(9:ℕ):F)*(↑(1024:ℕ):F)+(↑(384:ℕ):F))*q^12*l*k1^5*j2*j4+
    ((↑(123:ℕ):F)*(↑(1024:ℕ):F)+(↑(520:ℕ):F))*q^11*a*k1^3*k2*j2*j4))))+
    (((((↑(69:ℕ):F)*(↑(1024:ℕ):F)+(↑(864:ℕ):F))*q^15*j^2*a*k1^3*k2*j2*j4+
    ((↑(60:ℕ):F)*(↑(1024:ℕ):F)+(↑(0:ℕ):F))*q^15*b*k1^3*k2*j2*j4)+
    (((↑(24:ℕ):F)*(↑(1024:ℕ):F)+(↑(96:ℕ):F))*q^13*l*k1^3*k2*j2*j4+
    ((↑(17:ℕ):F)*(↑(1024:ℕ):F)+(↑(608:ℕ):F))*q^12*a*k1*k2^2*j2*j4))+
    ((((↑(9:ℕ):F)*(↑(1024:ℕ):F)+(↑(320:ℕ):F))*q^16*j^2*a*k1*k2^2*j2*j4+
    ((↑(8:ℕ):F)*(↑(1024:ℕ):F)+(↑(256:ℕ):F))*q^16*b*k1*k2^2*j2*j4)+
    (3264*q^14*l*k1*k2^2*j2*j4+
    (((↑(7:ℕ):F)*(↑(1024:ℕ):F)+(↑(232:ℕ):F))*q^12*a*k1^2*k3*j2*j4+
    ((↑(4:ℕ):F)*(↑(1024:ℕ):F)+(↑(288:ℕ):F))*q^16*j^2*a*k1^2*k3*j2*j4)))))

theorem read_block2_15 : read55 h r block2_15 = raw_block2_15 (k h) (j h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[3] (k h)) (δ^[4] (k h)) (δ^[2] (j h)) (δ^[4] (j h)) := rfl

theorem rate_block2_15 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 k3 k4 j2 j4 ε z : F}
    {ra rb rl rk2 rk3 rk4 rj2 rj4 rz : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hk2 : Reduces O (ε^2*z*k2) rk2)
    (hk3 : Reduces O (ε^3*z^2*k3) rk3)
    (hk4 : Reduces O (ε^4*z^3*k4) rk4)
    (hj2 : Reduces O (ε^2*z*j2) rj2)
    (hj4 : Reduces O (ε^4*z^3*j4) rj4)
    (hz : Reduces O z rz) :
    Reduces O (ε^11 * z^6 * raw_block2_15 q j a b l k1 k2 k3 k4 j2 j4)
      (16624*ra*rj2*rj4*rz^2+35328*rb*rj2*rj4*rz^2+9600*rl*rj2*rj4*rz^2+126472*ra*rk2*rj2*rj4*rz+61440*rb*rk2*rj2*rj4*rz+24672*rl*rk2*rj2*rj4*rz+18016*ra*rk2^2*rj2*rj4+8448*rb*rk2^2*rj2*rj4+3264*rl*rk2^2*rj2*rj4+7400*ra*rk3*rj2*rj4) := by
  unfold raw_block2_15
  convert (((((((((((num57 O 2304).mul (hq.pow 11)).mul hj).mul ha).mul hk1).mul (hk2.pow 3)).mul hj4).add
    (((((((((num57 O 29808).mul (hq.pow 10)).mul hj).mul ha).mul (hk1.pow 4)).mul hk3).mul hj4).mul hz).neg)).add
    (((((((((num57 O 9648).mul (hq.pow 11)).mul hj).mul ha).mul (hk1.pow 2)).mul hk2).mul hk3).mul hj4).add
    (((((((num57 O 2432).mul (hq.pow 11)).mul hj).mul ha).mul (hk1.pow 3)).mul hk4).mul hj4))).add
    (((((((((num57 O 16624).mul (hq.pow 10)).mul ha).mul (hk1.pow 5)).mul hj2).mul hj4).mul (hz.pow 2)).add
    ((((((((num57 O 41792).mul (hq.pow 14)).mul (hj.pow 2)).mul ha).mul (hk1.pow 5)).mul hj2).mul hj4).mul (hz.pow 2))).add
    ((((((((num57 O 35328).mul (hq.pow 14)).mul hb).mul (hk1.pow 5)).mul hj2).mul hj4).mul (hz.pow 2)).add
    ((((((((num57 O 9600).mul (hq.pow 12)).mul hl).mul (hk1.pow 5)).mul hj2).mul hj4).mul (hz.pow 2)).add
    ((((((((num57 O 126472).mul (hq.pow 11)).mul ha).mul (hk1.pow 3)).mul hk2).mul hj2).mul hj4).mul hz))))).add
    ((((((((((((num57 O 71520).mul (hq.pow 15)).mul (hj.pow 2)).mul ha).mul (hk1.pow 3)).mul hk2).mul hj2).mul hj4).mul hz).add
    ((((((((num57 O 61440).mul (hq.pow 15)).mul hb).mul (hk1.pow 3)).mul hk2).mul hj2).mul hj4).mul hz)).add
    (((((((((num57 O 24672).mul (hq.pow 13)).mul hl).mul (hk1.pow 3)).mul hk2).mul hj2).mul hj4).mul hz).add
    (((((((num57 O 18016).mul (hq.pow 12)).mul ha).mul hk1).mul (hk2.pow 2)).mul hj2).mul hj4))).add
    ((((((((((num57 O 9536).mul (hq.pow 16)).mul (hj.pow 2)).mul ha).mul hk1).mul (hk2.pow 2)).mul hj2).mul hj4).add
    (((((((num57 O 8448).mul (hq.pow 16)).mul hb).mul hk1).mul (hk2.pow 2)).mul hj2).mul hj4)).add
    ((((((((num57 O 3264).mul (hq.pow 14)).mul hl).mul hk1).mul (hk2.pow 2)).mul hj2).mul hj4).add
    ((((((((num57 O 7400).mul (hq.pow 12)).mul ha).mul (hk1.pow 2)).mul hk3).mul hj2).mul hj4).add
    ((((((((num57 O 4384).mul (hq.pow 16)).mul (hj.pow 2)).mul ha).mul (hk1.pow 2)).mul hk3).mul hj2).mul hj4)))))) using 1 <;> ring

noncomputable def raw_block2_16 {F : Type} [Field F] (q j a b l k1 k2 k3 j2 j3 j4 : F) : F :=
  ((((3840*q^16*b*k1^2*k3*j2*j4+
    1632*q^14*l*k1^2*k3*j2*j4)+
    (((↑(83:ℕ):F)*(↑(1024:ℕ):F)+(↑(648:ℕ):F))*q^16*j*a*k1^3*j2^2*j4+
    ((↑(24:ℕ):F)*(↑(1024:ℕ):F)+(↑(640:ℕ):F))*q^17*j*a*k1*k2*j2^2*j4))+
    ((2516*q^18*a*k1*j2^3*j4+
    784*q^22*j^2*a*k1*j2^3*j4)+
    (672*q^22*b*k1*j2^3*j4+
    (336*q^20*l*k1*j2^3*j4+
    ((↑(22:ℕ):F)*(↑(1024:ℕ):F)+(↑(888:ℕ):F))*q^11*a*k1^4*j3*j4))))+
    (((((↑(13:ℕ):F)*(↑(1024:ℕ):F)+(↑(208:ℕ):F))*q^15*j^2*a*k1^4*j3*j4+
    ((↑(11:ℕ):F)*(↑(1024:ℕ):F)+(↑(256:ℕ):F))*q^15*b*k1^4*j3*j4)+
    (((↑(4:ℕ):F)*(↑(1024:ℕ):F)+(↑(464:ℕ):F))*q^13*l*k1^4*j3*j4+
    ((↑(12:ℕ):F)*(↑(1024:ℕ):F)+(↑(592:ℕ):F))*q^12*a*k1^2*k2*j3*j4))+
    ((((↑(7:ℕ):F)*(↑(1024:ℕ):F)+(↑(592:ℕ):F))*q^16*j^2*a*k1^2*k2*j3*j4+
    ((↑(6:ℕ):F)*(↑(1024:ℕ):F)+(↑(576:ℕ):F))*q^16*b*k1^2*k2*j3*j4)+
    (3120*q^14*l*k1^2*k2*j3*j4+
    (((↑(14:ℕ):F)*(↑(1024:ℕ):F)+(↑(364:ℕ):F))*q^17*j*a*k1^2*j2*j3*j4+
    1288*q^12*a*k1^3*j4^2)))))

theorem read_block2_16 : read55 h r block2_16 = raw_block2_16 (k h) (j h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[3] (k h)) (δ^[2] (j h)) (δ^[3] (j h)) (δ^[4] (j h)) := rfl

theorem rate_block2_16 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 k3 j2 j3 j4 ε z : F}
    {ra rb rl rk2 rk3 rj2 rj3 rj4 rz : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hk2 : Reduces O (ε^2*z*k2) rk2)
    (hk3 : Reduces O (ε^3*z^2*k3) rk3)
    (hj2 : Reduces O (ε^2*z*j2) rj2)
    (hj3 : Reduces O (ε^3*z^2*j3) rj3)
    (hj4 : Reduces O (ε^4*z^3*j4) rj4)
    (hz : Reduces O z rz) :
    Reduces O (ε^11 * z^6 * raw_block2_16 q j a b l k1 k2 k3 j2 j3 j4)
      (3840*rb*rk3*rj2*rj4+1632*rl*rk3*rj2*rj4+2516*ra*rj2^3*rj4+672*rb*rj2^3*rj4+336*rl*rj2^3*rj4+23416*ra*rj3*rj4*rz+11520*rb*rj3*rj4*rz+4560*rl*rj3*rj4*rz+12880*ra*rk2*rj3*rj4+6720*rb*rk2*rj3*rj4+3120*rl*rk2*rj3*rj4+1288*ra*rj4^2) := by
  unfold raw_block2_16
  convert (((((((((((num57 O 3840).mul (hq.pow 16)).mul hb).mul (hk1.pow 2)).mul hk3).mul hj2).mul hj4).add
    (((((((num57 O 1632).mul (hq.pow 14)).mul hl).mul (hk1.pow 2)).mul hk3).mul hj2).mul hj4)).add
    (((((((((num57 O 85640).mul (hq.pow 16)).mul hj).mul ha).mul (hk1.pow 3)).mul (hj2.pow 2)).mul hj4).mul hz).add
    ((((((((num57 O 25216).mul (hq.pow 17)).mul hj).mul ha).mul hk1).mul hk2).mul (hj2.pow 2)).mul hj4))).add
    ((((((((num57 O 2516).mul (hq.pow 18)).mul ha).mul hk1).mul (hj2.pow 3)).mul hj4).add
    (((((((num57 O 784).mul (hq.pow 22)).mul (hj.pow 2)).mul ha).mul hk1).mul (hj2.pow 3)).mul hj4)).add
    (((((((num57 O 672).mul (hq.pow 22)).mul hb).mul hk1).mul (hj2.pow 3)).mul hj4).add
    (((((((num57 O 336).mul (hq.pow 20)).mul hl).mul hk1).mul (hj2.pow 3)).mul hj4).add
    (((((((num57 O 23416).mul (hq.pow 11)).mul ha).mul (hk1.pow 4)).mul hj3).mul hj4).mul hz))))).add
    (((((((((((num57 O 13520).mul (hq.pow 15)).mul (hj.pow 2)).mul ha).mul (hk1.pow 4)).mul hj3).mul hj4).mul hz).add
    (((((((num57 O 11520).mul (hq.pow 15)).mul hb).mul (hk1.pow 4)).mul hj3).mul hj4).mul hz)).add
    ((((((((num57 O 4560).mul (hq.pow 13)).mul hl).mul (hk1.pow 4)).mul hj3).mul hj4).mul hz).add
    (((((((num57 O 12880).mul (hq.pow 12)).mul ha).mul (hk1.pow 2)).mul hk2).mul hj3).mul hj4))).add
    ((((((((((num57 O 7760).mul (hq.pow 16)).mul (hj.pow 2)).mul ha).mul (hk1.pow 2)).mul hk2).mul hj3).mul hj4).add
    (((((((num57 O 6720).mul (hq.pow 16)).mul hb).mul (hk1.pow 2)).mul hk2).mul hj3).mul hj4)).add
    ((((((((num57 O 3120).mul (hq.pow 14)).mul hl).mul (hk1.pow 2)).mul hk2).mul hj3).mul hj4).add
    (((((((((num57 O 14700).mul (hq.pow 17)).mul hj).mul ha).mul (hk1.pow 2)).mul hj2).mul hj3).mul hj4).add
    (((((num57 O 1288).mul (hq.pow 12)).mul ha).mul (hk1.pow 3)).mul (hj4.pow 2))))))) using 1 <;> ring

noncomputable def raw_block2_17 {F : Type} [Field F] (q j a b l k1 k2 k3 j2 j3 j4 j5 : F) : F :=
  ((((560*q^16*j^2*a*k1^3*j4^2+
    480*q^16*b*k1^3*j4^2)+
    (240*q^14*l*k1^3*j4^2+
    3840*q^9*j*a*k1^6*j5))+
    (((-(((↑(11:ℕ):F)*(↑(1024:ℕ):F)+(↑(208:ℕ):F))*q^10*j*a*k1^4*k2*j5))+
    (-(2880*q^11*j*a*k1^2*k2^2*j5)))+
    ((-(432*q^11*j*a*k1^3*k3*j5))+
    (((↑(12:ℕ):F)*(↑(1024:ℕ):F)+(↑(272:ℕ):F))*q^11*a*k1^4*j2*j5+
    ((↑(6:ℕ):F)*(↑(1024:ℕ):F)+(↑(616:ℕ):F))*q^15*j^2*a*k1^4*j2*j5))))+
    (((((↑(5:ℕ):F)*(↑(1024:ℕ):F)+(↑(640:ℕ):F))*q^15*b*k1^4*j2*j5+
    2280*q^13*l*k1^4*j2*j5)+
    (((↑(10:ℕ):F)*(↑(1024:ℕ):F)+(↑(688:ℕ):F))*q^12*a*k1^2*k2*j2*j5+
    3880*q^16*j^2*a*k1^2*k2*j2*j5))+
    ((3360*q^16*b*k1^2*k2*j2*j5+
    1560*q^14*l*k1^2*k2*j2*j5)+
    (((↑(4:ℕ):F)*(↑(1024:ℕ):F)+(↑(32:ℕ):F))*q^17*j*a*k1^2*j2^2*j5+
    (2352*q^12*a*k1^3*j3*j5+
    840*q^16*j^2*a*k1^3*j3*j5)))))

theorem read_block2_17 : read55 h r block2_17 = raw_block2_17 (k h) (j h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[3] (k h)) (δ^[2] (j h)) (δ^[3] (j h)) (δ^[4] (j h)) (δ^[5] (j h)) := rfl

theorem rate_block2_17 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 k3 j2 j3 j4 j5 ε z : F}
    {ra rb rl rk2 rk3 rj2 rj3 rj4 rj5 rz : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hk2 : Reduces O (ε^2*z*k2) rk2)
    (hk3 : Reduces O (ε^3*z^2*k3) rk3)
    (hj2 : Reduces O (ε^2*z*j2) rj2)
    (hj3 : Reduces O (ε^3*z^2*j3) rj3)
    (hj4 : Reduces O (ε^4*z^3*j4) rj4)
    (hj5 : Reduces O (ε^5*z^4*j5) rj5)
    (hz : Reduces O z rz) :
    Reduces O (ε^11 * z^6 * raw_block2_17 q j a b l k1 k2 k3 j2 j3 j4 j5)
      (480*rb*rj4^2+240*rl*rj4^2+12560*ra*rj2*rj5*rz+5760*rb*rj2*rj5*rz+2280*rl*rj2*rj5*rz+10928*ra*rk2*rj2*rj5+3360*rb*rk2*rj2*rj5+1560*rl*rk2*rj2*rj5+2352*ra*rj3*rj5) := by
  unfold raw_block2_17
  convert ((((((((((num57 O 560).mul (hq.pow 16)).mul (hj.pow 2)).mul ha).mul (hk1.pow 3)).mul (hj4.pow 2)).add
    (((((num57 O 480).mul (hq.pow 16)).mul hb).mul (hk1.pow 3)).mul (hj4.pow 2))).add
    ((((((num57 O 240).mul (hq.pow 14)).mul hl).mul (hk1.pow 3)).mul (hj4.pow 2)).add
    (((((((num57 O 3840).mul (hq.pow 9)).mul hj).mul ha).mul (hk1.pow 6)).mul hj5).mul (hz.pow 2)))).add
    (((((((((((num57 O 11472).mul (hq.pow 10)).mul hj).mul ha).mul (hk1.pow 4)).mul hk2).mul hj5).mul hz).neg).add
    ((((((((num57 O 2880).mul (hq.pow 11)).mul hj).mul ha).mul (hk1.pow 2)).mul (hk2.pow 2)).mul hj5).neg)).add
    (((((((((num57 O 432).mul (hq.pow 11)).mul hj).mul ha).mul (hk1.pow 3)).mul hk3).mul hj5).neg).add
    ((((((((num57 O 12560).mul (hq.pow 11)).mul ha).mul (hk1.pow 4)).mul hj2).mul hj5).mul hz).add
    ((((((((num57 O 6760).mul (hq.pow 15)).mul (hj.pow 2)).mul ha).mul (hk1.pow 4)).mul hj2).mul hj5).mul hz))))).add
    ((((((((((num57 O 5760).mul (hq.pow 15)).mul hb).mul (hk1.pow 4)).mul hj2).mul hj5).mul hz).add
    (((((((num57 O 2280).mul (hq.pow 13)).mul hl).mul (hk1.pow 4)).mul hj2).mul hj5).mul hz)).add
    ((((((((num57 O 10928).mul (hq.pow 12)).mul ha).mul (hk1.pow 2)).mul hk2).mul hj2).mul hj5).add
    ((((((((num57 O 3880).mul (hq.pow 16)).mul (hj.pow 2)).mul ha).mul (hk1.pow 2)).mul hk2).mul hj2).mul hj5))).add
    (((((((((num57 O 3360).mul (hq.pow 16)).mul hb).mul (hk1.pow 2)).mul hk2).mul hj2).mul hj5).add
    (((((((num57 O 1560).mul (hq.pow 14)).mul hl).mul (hk1.pow 2)).mul hk2).mul hj2).mul hj5)).add
    ((((((((num57 O 4128).mul (hq.pow 17)).mul hj).mul ha).mul (hk1.pow 2)).mul (hj2.pow 2)).mul hj5).add
    (((((((num57 O 2352).mul (hq.pow 12)).mul ha).mul (hk1.pow 3)).mul hj3).mul hj5).add
    (((((((num57 O 840).mul (hq.pow 16)).mul (hj.pow 2)).mul ha).mul (hk1.pow 3)).mul hj3).mul hj5)))))) using 1 <;> ring

noncomputable def raw_block2_18 {F : Type} [Field F] (q j a b l k1 k2 j2 j3 j5 j6 k7 j7 : F) : F :=
  (((720*q^16*b*k1^3*j3*j5+
    (360*q^14*l*k1^3*j3*j5+
    (-(336*q^10*j*a*k1^5*j6))))+
    ((-(816*q^11*j*a*k1^3*k2*j6))+
    (1320*q^12*a*k1^3*j2*j6+
    336*q^16*j^2*a*k1^3*j2*j6)))+
    ((288*q^16*b*k1^3*j2*j6+
    (144*q^14*l*k1^3*j2*j6+
    352*q^6*a*k1^4*k7))+
    ((224*q^10*j^2*a*k1^4*k7+
    192*q^10*b*k1^4*k7)+
    (96*q^8*l*k1^4*k7+
    (-(48*q^11*j*a*k1^4*j7))))))

theorem read_block2_18 : read55 h r block2_18 = raw_block2_18 (k h) (j h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (δ^[1] (k h)) (δ^[2] (k h)) (δ^[2] (j h)) (δ^[3] (j h)) (δ^[5] (j h)) (δ^[6] (j h)) (δ^[7] (k h)) (δ^[7] (j h)) := rfl

theorem rate_block2_18 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 j2 j3 j5 j6 k7 j7 ε z : F}
    {ra rb rl rk2 rj2 rj3 rj5 rj6 rk7 rj7 rz : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hk2 : Reduces O (ε^2*z*k2) rk2)
    (hj2 : Reduces O (ε^2*z*j2) rj2)
    (hj3 : Reduces O (ε^3*z^2*j3) rj3)
    (hj5 : Reduces O (ε^5*z^4*j5) rj5)
    (hj6 : Reduces O (ε^6*z^5*j6) rj6)
    (hk7 : Reduces O (ε^7*z^6*k7) rk7)
    (hj7 : Reduces O (ε^7*z^6*j7) rj7)
    (hz : Reduces O z rz) :
    Reduces O (ε^11 * z^6 * raw_block2_18 q j a b l k1 k2 j2 j3 j5 j6 k7 j7)
      (720*rb*rj3*rj5+360*rl*rj3*rj5+1320*ra*rj2*rj6+288*rb*rj2*rj6+144*rl*rj2*rj6+352*ra*rk7+192*rb*rk7+96*rl*rk7) := by
  unfold raw_block2_18
  convert (((((((((num57 O 720).mul (hq.pow 16)).mul hb).mul (hk1.pow 3)).mul hj3).mul hj5).add
    (((((((num57 O 360).mul (hq.pow 14)).mul hl).mul (hk1.pow 3)).mul hj3).mul hj5).add
    ((((((((num57 O 336).mul (hq.pow 10)).mul hj).mul ha).mul (hk1.pow 5)).mul hj6).mul hz).neg))).add
    (((((((((num57 O 816).mul (hq.pow 11)).mul hj).mul ha).mul (hk1.pow 3)).mul hk2).mul hj6).neg).add
    (((((((num57 O 1320).mul (hq.pow 12)).mul ha).mul (hk1.pow 3)).mul hj2).mul hj6).add
    (((((((num57 O 336).mul (hq.pow 16)).mul (hj.pow 2)).mul ha).mul (hk1.pow 3)).mul hj2).mul hj6)))).add
    ((((((((num57 O 288).mul (hq.pow 16)).mul hb).mul (hk1.pow 3)).mul hj2).mul hj6).add
    (((((((num57 O 144).mul (hq.pow 14)).mul hl).mul (hk1.pow 3)).mul hj2).mul hj6).add
    (((((num57 O 352).mul (hq.pow 6)).mul ha).mul (hk1.pow 4)).mul hk7))).add
    ((((((((num57 O 224).mul (hq.pow 10)).mul (hj.pow 2)).mul ha).mul (hk1.pow 4)).mul hk7).add
    (((((num57 O 192).mul (hq.pow 10)).mul hb).mul (hk1.pow 4)).mul hk7)).add
    ((((((num57 O 96).mul (hq.pow 8)).mul hl).mul (hk1.pow 4)).mul hk7).add
    (((((((num57 O 48).mul (hq.pow 11)).mul hj).mul ha).mul (hk1.pow 4)).mul hj7).neg))))) using 1 <;> ring

end QSR.Integration.Ord.AxisField.Fast
