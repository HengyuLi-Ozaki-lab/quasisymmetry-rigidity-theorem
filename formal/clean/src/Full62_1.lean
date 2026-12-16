import Scale60_1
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


theorem full_block1_0 {F : Type} [Field F] {O : ValuationSubring F}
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
    Reduces O (ε^10 * z^5 * raw_block1_0 q j a b l k1 k2)
      ((-(576000*ra*rz^5))+(-(96000*rb*rz^5))+(-(80640*rl*rz^5))+1944064*ra*rk2*rz^4+525312*rb*rk2*rz^4+360000*rl*rk2*rz^4+(-(2001664*ra*rk2^2*rz^3))+(-(949824*rb*rk2^2*rz^3))+(-(526560*rl*rk2^2*rz^3))+635968*ra*rk2^3*rz^2+628992*rb*rk2^3*rz^2+276672*rl*rk2^3*rz^2+(-(30624*ra*rk2^4*rz))) := by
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

theorem full_block1_1 {F : Type} [Field F] {O : ValuationSubring F}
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
    Reduces O (ε^10 * z^5 * raw_block1_1 q j a b l k1 k2 k3)
      ((-(112320*rb*rk2^4*rz))+(-(36864*rl*rk2^4*rz))+1152*rb*rk2^5+(-(377536*ra*rk3*rz^3))+(-(130176*rb*rk3*rz^3))+(-(79680*rl*rk3*rz^3))+590848*ra*rk2*rk3*rz^2+360576*rb*rk2*rk3*rz^2+182208*rl*rk2*rk3*rz^2+(-(153248*ra*rk2^2*rk3*rz))+(-(226176*rb*rk2^2*rk3*rz))+(-(89760*rl*rk2^2*rk3*rz))+16512*rb*rk2^3*rk3) := by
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

theorem full_block1_2 {F : Type} [Field F] {O : ValuationSubring F}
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
    Reduces O (ε^10 * z^5 * raw_block1_2 q j a b l k1 k2 k3 k4)
      (4032*rl*rk2^3*rk3+(-(37856*ra*rk3^2*rz))+(-(28032*rb*rk3^2*rz))+(-(12576*rl*rk3^2*rz))+4320*ra*rk2*rk3^2+14208*rb*rk2*rk3^2+4896*rl*rk2*rk3^2+54464*ra*rk4*rz^2+18240*rb*rk4*rz^2+12000*rl*rk4*rz^2+(-(65056*ra*rk2*rk4*rz))+(-(40128*rb*rk2*rk4*rz))+(-(20640*rl*rk2*rk4*rz))+8160*ra*rk2^2*rk4) := by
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

theorem full_block1_3 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 k3 k4 k5 k6 ε z : F}
    {ra rb rl rk2 rk3 rk4 rk5 rk6 rz : ResidueField O}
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
    (hk6 : Reduces O (ε^6*z^5*k6) rk6)
    (hz : Reduces O z rz) :
    Reduces O (ε^10 * z^5 * raw_block1_3 q j a b l k1 k2 k3 k4 k5 k6)
      (12864*rb*rk2^2*rk4+5184*rl*rk2^2*rk4+5600*ra*rk3*rk4+3840*rb*rk3*rk4+1632*rl*rk3*rk4+(-(5920*ra*rk5*rz))+(-(2304*rb*rk5*rz))+(-(1440*rl*rk5*rz))+4128*ra*rk2*rk5+3072*rb*rk2*rk5+1440*rl*rk2*rk5+352*ra*rk6+192*rb*rk6) := by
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

theorem full_block1_4 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 k3 k4 k5 k6 j2 ε z : F}
    {ra rb rl rk2 rk3 rk4 rk5 rk6 rj2 rz : ResidueField O}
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
    (hk6 : Reduces O (ε^6*z^5*k6) rk6)
    (hj2 : Reduces O (ε^2*z*j2) rj2)
    (hz : Reduces O z rz) :
    Reduces O (ε^10 * z^5 * raw_block1_4 q j a b l k1 k2 k3 k4 k5 k6 j2)
      (96*rl*rk6+(-(15648*ra*rj2^2*rz^3))+2784*rb*rj2^2*rz^3+(-(1152*rl*rj2^2*rz^3))+50656*ra*rk2*rj2^2*rz^2) := by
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

theorem full_block1_5 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 k3 j2 ε z : F}
    {ra rb rl rk2 rk3 rj2 rz : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hk2 : Reduces O (ε^2*z*k2) rk2)
    (hk3 : Reduces O (ε^3*z^2*k3) rk3)
    (hj2 : Reduces O (ε^2*z*j2) rj2)
    (hz : Reduces O z rz) :
    Reduces O (ε^10 * z^5 * raw_block1_5 q j a b l k1 k2 k3 j2)
      (56544*rb*rk2*rj2^2*rz^2+20976*rl*rk2*rj2^2*rz^2+59152*ra*rk2^2*rj2^2*rz+13488*rb*rk2^2*rj2^2*rz+5856*rl*rk2^2*rj2^2*rz+(-(1296*ra*rk2^3*rj2^2))+576*rb*rk2^3*rj2^2+10832*ra*rk3*rj2^2*rz+2784*rb*rk3*rj2^2*rz+1200*rl*rk3*rj2^2*rz+(-(2136*ra*rk2*rk3*rj2^2))+1824*rb*rk2*rk3*rj2^2+432*rl*rk2*rk3*rj2^2) := by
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

theorem full_block1_6 {F : Type} [Field F] {O : ValuationSubring F}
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
    Reduces O (ε^10 * z^5 * raw_block1_6 q j a b l k1 k2 k3 k4 j2 j3)
      ((-(312*ra*rk4*rj2^2))+336*rb*rk4*rj2^2+144*rl*rk4*rj2^2+2424*ra*rj2^4*rz+648*rb*rj2^4*rz+360*rl*rj2^4*rz+(-(324*ra*rk2*rj2^4))+72*rb*rk2*rj2^4) := by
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

theorem full_block1_7 {F : Type} [Field F] {O : ValuationSubring F}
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
    Reduces O (ε^10 * z^5 * raw_block1_7 q j a b l k1 k2 k3 k4 j2 j3)
      (12096*ra*rj2*rj3*rz^2+15552*rb*rj2*rj3*rz^2+4896*rl*rj2*rj3*rz^2+63264*ra*rk2*rj2*rj3*rz+27216*rb*rk2*rj2*rj3*rz+11736*rl*rk2*rj2*rj3*rz+2808*ra*rk2^2*rj2*rj3+3168*rb*rk2^2*rj2*rj3+1008*rl*rk2^2*rj2*rj3+24*ra*rk3*rj2*rj3) := by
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

theorem full_block1_8 {F : Type} [Field F] {O : ValuationSubring F}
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
    Reduces O (ε^10 * z^5 * raw_block1_8 q j a b l k1 k2 k3 j2 j3)
      (1296*rb*rk3*rj2*rj3+504*rl*rk3*rj2*rj3+492*ra*rj2^3*rj3+216*rb*rj2^3*rj3+108*rl*rj2^3*rj3+6480*ra*rj3^2*rz+2736*rb*rj3^2*rz+1152*rl*rj3^2*rz+1872*ra*rk2*rj3^2+1584*rb*rk2*rj3^2+720*rl*rk2*rj3^2) := by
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

theorem full_block1_9 {F : Type} [Field F] {O : ValuationSubring F}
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
    Reduces O (ε^10 * z^5 * raw_block1_9 q j a b l k1 k2 k3 j2 j3 j4 j5)
      (9168*ra*rj2*rj4*rz+3648*rb*rj2*rj4*rz+1536*rl*rj2*rj4*rz+5272*ra*rk2*rj2*rj4+2112*rb*rk2*rj2*rj4+960*rl*rk2*rj2*rj4+1288*ra*rj3*rj4+480*rb*rj3*rj4+240*rl*rj3*rj4) := by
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

theorem full_block1_10 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 k2 j2 j5 j6 ε z : F}
    {ra rb rl rk2 rj2 rj5 rj6 : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hk2 : Reduces O (ε^2*z*k2) rk2)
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
