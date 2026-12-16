import Scale60_0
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


theorem full_block0_0 {F : Type} [Field F] {O : ValuationSubring F}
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
    Reduces O (ε^9 * z^4 * raw_block0_0 q j a b l k1 k2)
      (64000*ra*rz^4+19200*rb*rz^4+11520*rl*rz^4+(-(171008*ra*rk2*rz^3))+(-(88128*rb*rk2*rz^3))+(-(42720*rl*rk2*rz^3))+114944*ra*rk2^2*rz^2+110976*rb*rk2^2*rz^2+45504*rl*rk2^2*rz^2+(-(10208*ra*rk2^3*rz))+(-(37056*rb*rk2^3*rz))+(-(12288*rl*rk2^3*rz))+1152*rb*rk2^4) := by
  unfold raw_block0_0
  convert (((((((((num57 O 64000).mul hq).mul ha).mul (hk1.pow 9)).mul (hz.pow 4)).add
    ((((((num57 O 21760).mul (hq.pow 5)).mul (hj.pow 2)).mul ha).mul (hk1.pow 9)).mul (hz.pow 4))).add
    ((((((num57 O 19200).mul (hq.pow 5)).mul hb).mul (hk1.pow 9)).mul (hz.pow 4)).add
    (((((num57 O 11520).mul (hq.pow 3)).mul hl).mul (hk1.pow 9)).mul (hz.pow 4)))).add
    (((((((((num57 O 171008).mul (hq.pow 2)).mul ha).mul (hk1.pow 7)).mul hk2).mul (hz.pow 3)).neg).add
    ((((((((num57 O 99744).mul (hq.pow 6)).mul (hj.pow 2)).mul ha).mul (hk1.pow 7)).mul hk2).mul (hz.pow 3)).neg)).add
    ((((((((num57 O 88128).mul (hq.pow 6)).mul hb).mul (hk1.pow 7)).mul hk2).mul (hz.pow 3)).neg).add
    ((((((((num57 O 42720).mul (hq.pow 4)).mul hl).mul (hk1.pow 7)).mul hk2).mul (hz.pow 3)).neg).add
    ((((((num57 O 114944).mul (hq.pow 3)).mul ha).mul (hk1.pow 5)).mul (hk2.pow 2)).mul (hz.pow 2)))))).add
    ((((((((((num57 O 125120).mul (hq.pow 7)).mul (hj.pow 2)).mul ha).mul (hk1.pow 5)).mul (hk2.pow 2)).mul (hz.pow 2)).add
    ((((((num57 O 110976).mul (hq.pow 7)).mul hb).mul (hk1.pow 5)).mul (hk2.pow 2)).mul (hz.pow 2))).add
    (((((((num57 O 45504).mul (hq.pow 5)).mul hl).mul (hk1.pow 5)).mul (hk2.pow 2)).mul (hz.pow 2)).add
    (((((((num57 O 10208).mul (hq.pow 4)).mul ha).mul (hk1.pow 3)).mul (hk2.pow 3)).mul hz).neg))).add
    ((((((((((num57 O 41152).mul (hq.pow 8)).mul (hj.pow 2)).mul ha).mul (hk1.pow 3)).mul (hk2.pow 3)).mul hz).neg).add
    (((((((num57 O 37056).mul (hq.pow 8)).mul hb).mul (hk1.pow 3)).mul (hk2.pow 3)).mul hz).neg)).add
    ((((((((num57 O 12288).mul (hq.pow 6)).mul hl).mul (hk1.pow 3)).mul (hk2.pow 3)).mul hz).neg).add
    (((((((num57 O 1152).mul (hq.pow 9)).mul (hj.pow 2)).mul ha).mul hk1).mul (hk2.pow 4)).add
    (((((num57 O 1152).mul (hq.pow 9)).mul hb).mul hk1).mul (hk2.pow 4))))))) using 1 <;> ring

theorem full_block0_1 {F : Type} [Field F] {O : ValuationSubring F}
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
    Reduces O (ε^9 * z^4 * raw_block0_1 q j a b l k1 k2 k3 k4)
      (29504*ra*rk3*rz^2+14016*rb*rk3*rz^2+7392*rl*rk3*rz^2+(-(30656*ra*rk2*rk3*rz))+(-(27264*rb*rk2*rk3*rz))+(-(11712*rl*rk2*rk3*rz))+5952*rb*rk2^2*rk3+2016*rl*rk2^2*rk3+1440*ra*rk3^2+768*rb*rk3^2+288*rl*rk3^2+(-(4160*ra*rk4*rz))+(-(2112*rb*rk4*rz))) := by
  unfold raw_block0_1
  convert ((((((((((num57 O 29504).mul (hq.pow 3)).mul ha).mul (hk1.pow 6)).mul hk3).mul (hz.pow 2)).add
    (((((((num57 O 15904).mul (hq.pow 7)).mul (hj.pow 2)).mul ha).mul (hk1.pow 6)).mul hk3).mul (hz.pow 2))).add
    (((((((num57 O 14016).mul (hq.pow 7)).mul hb).mul (hk1.pow 6)).mul hk3).mul (hz.pow 2)).add
    ((((((num57 O 7392).mul (hq.pow 5)).mul hl).mul (hk1.pow 6)).mul hk3).mul (hz.pow 2)))).add
    ((((((((((num57 O 30656).mul (hq.pow 4)).mul ha).mul (hk1.pow 4)).mul hk2).mul hk3).mul hz).neg).add
    (((((((((num57 O 30976).mul (hq.pow 8)).mul (hj.pow 2)).mul ha).mul (hk1.pow 4)).mul hk2).mul hk3).mul hz).neg)).add
    (((((((((num57 O 27264).mul (hq.pow 8)).mul hb).mul (hk1.pow 4)).mul hk2).mul hk3).mul hz).neg).add
    (((((((((num57 O 11712).mul (hq.pow 6)).mul hl).mul (hk1.pow 4)).mul hk2).mul hk3).mul hz).neg).add
    (((((((num57 O 6624).mul (hq.pow 9)).mul (hj.pow 2)).mul ha).mul (hk1.pow 2)).mul (hk2.pow 2)).mul hk3))))).add
    (((((((((num57 O 5952).mul (hq.pow 9)).mul hb).mul (hk1.pow 2)).mul (hk2.pow 2)).mul hk3).add
    ((((((num57 O 2016).mul (hq.pow 7)).mul hl).mul (hk1.pow 2)).mul (hk2.pow 2)).mul hk3)).add
    ((((((num57 O 1440).mul (hq.pow 5)).mul ha).mul (hk1.pow 3)).mul (hk3.pow 2)).add
    ((((((num57 O 864).mul (hq.pow 9)).mul (hj.pow 2)).mul ha).mul (hk1.pow 3)).mul (hk3.pow 2)))).add
    (((((((num57 O 768).mul (hq.pow 9)).mul hb).mul (hk1.pow 3)).mul (hk3.pow 2)).add
    (((((num57 O 288).mul (hq.pow 7)).mul hl).mul (hk1.pow 3)).mul (hk3.pow 2))).add
    ((((((((num57 O 4160).mul (hq.pow 4)).mul ha).mul (hk1.pow 5)).mul hk4).mul hz).neg).add
    (((((((((num57 O 2432).mul (hq.pow 8)).mul (hj.pow 2)).mul ha).mul (hk1.pow 5)).mul hk4).mul hz).neg).add
    (((((((num57 O 2112).mul (hq.pow 8)).mul hb).mul (hk1.pow 5)).mul hk4).mul hz).neg)))))) using 1 <;> ring

theorem full_block0_2 {F : Type} [Field F] {O : ValuationSubring F}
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
    Reduces O (ε^9 * z^4 * raw_block0_2 q j a b l k1 k2 k3 k4 k5 j2)
      ((-(1152*rl*rk4*rz))+2720*ra*rk2*rk4+2304*rb*rk2*rk4+1056*rl*rk2*rk4+352*ra*rk5+192*rb*rk5+96*rl*rk5+3616*ra*rj2^2*rz^2) := by
  unfold raw_block0_2
  convert (((((((((((num57 O 1152).mul (hq.pow 6)).mul hl).mul (hk1.pow 5)).mul hk4).mul hz).neg).add
    ((((((num57 O 2720).mul (hq.pow 5)).mul ha).mul (hk1.pow 3)).mul hk2).mul hk4)).add
    ((((((((num57 O 2656).mul (hq.pow 9)).mul (hj.pow 2)).mul ha).mul (hk1.pow 3)).mul hk2).mul hk4).add
    ((((((num57 O 2304).mul (hq.pow 9)).mul hb).mul (hk1.pow 3)).mul hk2).mul hk4))).add
    ((((((((num57 O 1056).mul (hq.pow 7)).mul hl).mul (hk1.pow 3)).mul hk2).mul hk4).add
    (((((num57 O 352).mul (hq.pow 5)).mul ha).mul (hk1.pow 4)).mul hk5)).add
    (((((((num57 O 224).mul (hq.pow 9)).mul (hj.pow 2)).mul ha).mul (hk1.pow 4)).mul hk5).add
    ((((((num57 O 192).mul (hq.pow 9)).mul hb).mul (hk1.pow 4)).mul hk5).add
    (((((num57 O 96).mul (hq.pow 7)).mul hl).mul (hk1.pow 4)).mul hk5))))).add
    (((((((((((num57 O 16576).mul (hq.pow 7)).mul hj).mul ha).mul (hk1.pow 7)).mul hj2).mul (hz.pow 3)).neg).add
    ((((((((num57 O 59872).mul (hq.pow 8)).mul hj).mul ha).mul (hk1.pow 5)).mul hk2).mul hj2).mul (hz.pow 2))).add
    ((((((((((num57 O 53840).mul (hq.pow 9)).mul hj).mul ha).mul (hk1.pow 3)).mul (hk2.pow 2)).mul hj2).mul hz).neg).add
    (((((((num57 O 3744).mul (hq.pow 10)).mul hj).mul ha).mul hk1).mul (hk2.pow 3)).mul hj2))).add
    (((((((((((num57 O 11904).mul (hq.pow 9)).mul hj).mul ha).mul (hk1.pow 4)).mul hk3).mul hj2).mul hz).neg).add
    ((((((((num57 O 8640).mul (hq.pow 10)).mul hj).mul ha).mul (hk1.pow 2)).mul hk2).mul hk3).mul hj2)).add
    ((((((((num57 O 1616).mul (hq.pow 10)).mul hj).mul ha).mul (hk1.pow 3)).mul hk4).mul hj2).add
    (((((((num57 O 3616).mul (hq.pow 9)).mul ha).mul (hk1.pow 5)).mul (hj2.pow 2)).mul (hz.pow 2)).add
    (((((((num57 O 2992).mul (hq.pow 13)).mul (hj.pow 2)).mul ha).mul (hk1.pow 5)).mul (hj2.pow 2)).mul (hz.pow 2))))))) using 1 <;> ring

theorem full_block0_3 {F : Type} [Field F] {O : ValuationSubring F}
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
    Reduces O (ε^9 * z^4 * raw_block0_3 q j a b l k1 k2 k3 j2 j3)
      (2496*rb*rj2^2*rz^2+1008*rl*rj2^2*rz^2+12816*ra*rk2*rj2^2*rz+4464*rb*rk2*rj2^2*rz+2160*rl*rk2*rj2^2*rz+(-(384*ra*rk2^2*rj2^2))+288*rb*rk2^2*rj2^2+(-(768*ra*rk3*rj2^2))+48*rb*rk3*rj2^2+(-(96*ra*rj2^4))) := by
  unfold raw_block0_3
  convert ((((((((((num57 O 2496).mul (hq.pow 13)).mul hb).mul (hk1.pow 5)).mul (hj2.pow 2)).mul (hz.pow 2)).add
    ((((((num57 O 1008).mul (hq.pow 11)).mul hl).mul (hk1.pow 5)).mul (hj2.pow 2)).mul (hz.pow 2))).add
    ((((((((num57 O 12816).mul (hq.pow 10)).mul ha).mul (hk1.pow 3)).mul hk2).mul (hj2.pow 2)).mul hz).add
    ((((((((num57 O 5184).mul (hq.pow 14)).mul (hj.pow 2)).mul ha).mul (hk1.pow 3)).mul hk2).mul (hj2.pow 2)).mul hz))).add
    (((((((((num57 O 4464).mul (hq.pow 14)).mul hb).mul (hk1.pow 3)).mul hk2).mul (hj2.pow 2)).mul hz).add
    (((((((num57 O 2160).mul (hq.pow 12)).mul hl).mul (hk1.pow 3)).mul hk2).mul (hj2.pow 2)).mul hz)).add
    ((((((((num57 O 384).mul (hq.pow 11)).mul ha).mul hk1).mul (hk2.pow 2)).mul (hj2.pow 2)).neg).add
    ((((((((num57 O 288).mul (hq.pow 15)).mul (hj.pow 2)).mul ha).mul hk1).mul (hk2.pow 2)).mul (hj2.pow 2)).add
    ((((((num57 O 288).mul (hq.pow 15)).mul hb).mul hk1).mul (hk2.pow 2)).mul (hj2.pow 2)))))).add
    ((((((((((num57 O 768).mul (hq.pow 11)).mul ha).mul (hk1.pow 2)).mul hk3).mul (hj2.pow 2)).neg).add
    (((((((num57 O 48).mul (hq.pow 15)).mul (hj.pow 2)).mul ha).mul (hk1.pow 2)).mul hk3).mul (hj2.pow 2))).add
    (((((((num57 O 48).mul (hq.pow 15)).mul hb).mul (hk1.pow 2)).mul hk3).mul (hj2.pow 2)).add
    (((((((num57 O 4448).mul (hq.pow 15)).mul hj).mul ha).mul (hk1.pow 3)).mul (hj2.pow 3)).mul hz))).add
    (((((((((num57 O 936).mul (hq.pow 16)).mul hj).mul ha).mul hk1).mul hk2).mul (hj2.pow 3)).add
    ((((((num57 O 96).mul (hq.pow 17)).mul ha).mul hk1).mul (hj2.pow 4)).neg)).add
    ((((((((num57 O 3168).mul (hq.pow 8)).mul hj).mul ha).mul (hk1.pow 6)).mul hj3).mul (hz.pow 2)).add
    ((((((((((num57 O 8112).mul (hq.pow 9)).mul hj).mul ha).mul (hk1.pow 4)).mul hk2).mul hj3).mul hz).neg).add
    (((((((num57 O 288).mul (hq.pow 10)).mul hj).mul ha).mul (hk1.pow 2)).mul (hk2.pow 2)).mul hj3)))))) using 1 <;> ring

theorem full_block0_4 {F : Type} [Field F] {O : ValuationSubring F}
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
    Reduces O (ε^9 * z^4 * raw_block0_4 q j a b l k1 k2 k3 j2 j3 j4)
      (6240*ra*rj2*rj3*rz+2016*rb*rj2*rj3*rz+936*rl*rj2*rj3*rz+1152*ra*rk2*rj2*rj3+1152*rb*rk2*rj2*rj3+504*rl*rk2*rj2*rj3+240*ra*rj3^2+144*rb*rj3^2+72*rl*rj3^2+808*ra*rj2*rj4) := by
  unfold raw_block0_4
  convert (((((((((((num57 O 624).mul (hq.pow 10)).mul hj).mul ha).mul (hk1.pow 3)).mul hk3).mul hj3).add
    (((((((num57 O 6240).mul (hq.pow 10)).mul ha).mul (hk1.pow 4)).mul hj2).mul hj3).mul hz)).add
    (((((((((num57 O 2376).mul (hq.pow 14)).mul (hj.pow 2)).mul ha).mul (hk1.pow 4)).mul hj2).mul hj3).mul hz).add
    (((((((num57 O 2016).mul (hq.pow 14)).mul hb).mul (hk1.pow 4)).mul hj2).mul hj3).mul hz))).add
    (((((((((num57 O 936).mul (hq.pow 12)).mul hl).mul (hk1.pow 4)).mul hj2).mul hj3).mul hz).add
    (((((((num57 O 1152).mul (hq.pow 11)).mul ha).mul (hk1.pow 2)).mul hk2).mul hj2).mul hj3)).add
    (((((((((num57 O 1320).mul (hq.pow 15)).mul (hj.pow 2)).mul ha).mul (hk1.pow 2)).mul hk2).mul hj2).mul hj3).add
    ((((((((num57 O 1152).mul (hq.pow 15)).mul hb).mul (hk1.pow 2)).mul hk2).mul hj2).mul hj3).add
    (((((((num57 O 504).mul (hq.pow 13)).mul hl).mul (hk1.pow 2)).mul hk2).mul hj2).mul hj3))))).add
    ((((((((((num57 O 1296).mul (hq.pow 16)).mul hj).mul ha).mul (hk1.pow 2)).mul (hj2.pow 2)).mul hj3).add
    (((((num57 O 240).mul (hq.pow 11)).mul ha).mul (hk1.pow 3)).mul (hj3.pow 2))).add
    (((((((num57 O 168).mul (hq.pow 15)).mul (hj.pow 2)).mul ha).mul (hk1.pow 3)).mul (hj3.pow 2)).add
    (((((num57 O 144).mul (hq.pow 15)).mul hb).mul (hk1.pow 3)).mul (hj3.pow 2)))).add
    (((((((num57 O 72).mul (hq.pow 13)).mul hl).mul (hk1.pow 3)).mul (hj3.pow 2)).add
    ((((((((num57 O 336).mul (hq.pow 9)).mul hj).mul ha).mul (hk1.pow 5)).mul hj4).mul hz).neg)).add
    (((((((((num57 O 432).mul (hq.pow 10)).mul hj).mul ha).mul (hk1.pow 3)).mul hk2).mul hj4).neg).add
    (((((((num57 O 808).mul (hq.pow 11)).mul ha).mul (hk1.pow 3)).mul hj2).mul hj4).add
    (((((((num57 O 224).mul (hq.pow 15)).mul (hj.pow 2)).mul ha).mul (hk1.pow 3)).mul hj2).mul hj4)))))) using 1 <;> ring

theorem full_block0_5 {F : Type} [Field F] {O : ValuationSubring F}
    {q j a b l k1 j2 j4 j5 ε z : F}
    {ra rb rl rj2 rj4 rj5 : ResidueField O}
    (hq : Reduces O q 1)
    (hj : Reduces O j 0)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O (ε*k1) 1)
    (hj2 : Reduces O (ε^2*z*j2) rj2)
    (hj4 : Reduces O (ε^4*z^3*j4) rj4)
    (hj5 : Reduces O (ε^5*z^4*j5) rj5) :
    Reduces O (ε^9 * z^4 * raw_block0_5 q j a b l k1 j2 j4 j5)
      (192*rb*rj2*rj4+96*rl*rj2*rj4) := by
  unfold raw_block0_5
  convert (((((((num57 O 192).mul (hq.pow 15)).mul hb).mul (hk1.pow 3)).mul hj2).mul hj4).add
    (((((((num57 O 96).mul (hq.pow 13)).mul hl).mul (hk1.pow 3)).mul hj2).mul hj4).add
    (((((((num57 O 48).mul (hq.pow 10)).mul hj).mul ha).mul (hk1.pow 4)).mul hj5).neg))) using 1 <;> ring

end QSR.Integration.Ord.AxisField.Fast
