import Norm57
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 12000000
set_option maxRecDepth 9000

variable {F : Type} [Field F]
theorem num57 (O : ValuationSubring F) (n : ℕ) :
    Reduces O (n:F) (n:ResidueField O) :=
  ⟨n,map_natCast O.subtype n,map_natCast _ n⟩

theorem transport_g {O : ValuationSubring F} {q j a b l k1 k2 k3 k4 j2 j3 j4 z w : F}
    {rq rj ra rb rl rk1 rk2 rk3 rk4 rj2 rj3 rj4 rz rw : ResidueField O}
    (hq : Reduces O q rq)
    (hj : Reduces O j rj)
    (ha : Reduces O a ra)
    (hb : Reduces O b rb)
    (hl : Reduces O l rl)
    (hk1 : Reduces O k1 rk1)
    (hk2 : Reduces O k2 rk2)
    (hk3 : Reduces O k3 rk3)
    (hk4 : Reduces O k4 rk4)
    (hj2 : Reduces O j2 rj2)
    (hj3 : Reduces O j3 rj3)
    (hj4 : Reduces O j4 rj4)
    (hz : Reduces O z rz)
    (hw : Reduces O w rw) :
    Reduces O (norm57 q j a b l k1 k2 k3 k4 j2 j3 j4 z w)
      (norm57 rq rj ra rb rl rk1 rk2 rk3 rk4 rj2 rj3 rj4 rz rw) := by
  exact (((((((((((num57 O 2000).mul ha).mul (hk1.pow 6)).mul (hz.pow 4)).mul (hw.pow 2)).neg).add
    (((((((((num57 O 1360).mul (hq.pow 4)).mul (hj.pow 2)).mul ha).mul (hk1.pow 6)).mul (hz.pow 4)).mul (hw.pow 2)).neg).add
    (((((((num57 O 1200).mul (hq.pow 4)).mul hb).mul (hk1.pow 6)).mul (hz.pow 4)).mul (hw.pow 2)).neg))).add
    ((((((((num57 O 480).mul (hq.pow 2)).mul hl).mul (hk1.pow 6)).mul (hz.pow 4)).mul (hw.pow 2)).neg).add
    ((((((((num57 O 2336).mul hq).mul ha).mul (hk1.pow 4)).mul hk2).mul (hz.pow 3)).mul (hw.pow 2)).add
    ((((((((num57 O 2872).mul (hq.pow 5)).mul (hj.pow 2)).mul ha).mul (hk1.pow 4)).mul hk2).mul (hz.pow 3)).mul (hw.pow 2))))).add
    (((((((((num57 O 2544).mul (hq.pow 5)).mul hb).mul (hk1.pow 4)).mul hk2).mul (hz.pow 3)).mul (hw.pow 2)).add
    ((((((((num57 O 984).mul (hq.pow 3)).mul hl).mul (hk1.pow 4)).mul hk2).mul (hz.pow 3)).mul (hw.pow 2)).add
    (((((((num57 O 320).mul (hq.pow 2)).mul ha).mul (hk1.pow 2)).mul (hk2.pow 2)).mul (hz.pow 2)).mul (hw.pow 2)))).add
    ((((((((((num57 O 1280).mul (hq.pow 6)).mul (hj.pow 2)).mul ha).mul (hk1.pow 2)).mul (hk2.pow 2)).mul (hz.pow 2)).mul (hw.pow 2)).neg).add
    (((((((((num57 O 1152).mul (hq.pow 6)).mul hb).mul (hk1.pow 2)).mul (hk2.pow 2)).mul (hz.pow 2)).mul (hw.pow 2)).neg).add
    ((((((((num57 O 384).mul (hq.pow 4)).mul hl).mul (hk1.pow 2)).mul (hk2.pow 2)).mul (hz.pow 2)).mul (hw.pow 2)).neg))))).add
    ((((((((((num57 O 192).mul (hq.pow 3)).mul ha).mul (hk2.pow 3)).mul hz).mul (hw.pow 2)).neg).add
    ((((((((num57 O 48).mul (hq.pow 7)).mul (hj.pow 2)).mul ha).mul (hk2.pow 3)).mul hz).mul (hw.pow 2)).add
    ((((((num57 O 48).mul (hq.pow 7)).mul hb).mul (hk2.pow 3)).mul hz).mul (hw.pow 2)))).add
    (((((((((num57 O 600).mul (hq.pow 2)).mul ha).mul (hk1.pow 3)).mul hk3).mul (hz.pow 2)).mul hw).neg).add
    ((((((((((num57 O 552).mul (hq.pow 6)).mul (hj.pow 2)).mul ha).mul (hk1.pow 3)).mul hk3).mul (hz.pow 2)).mul hw).neg).add
    ((((((((num57 O 480).mul (hq.pow 6)).mul hb).mul (hk1.pow 3)).mul hk3).mul (hz.pow 2)).mul hw).neg)))).add
    ((((((((((num57 O 216).mul (hq.pow 4)).mul hl).mul (hk1.pow 3)).mul hk3).mul (hz.pow 2)).mul hw).neg).add
    ((((((((((num57 O 192).mul (hq.pow 3)).mul ha).mul hk1).mul hk2).mul hk3).mul hz).mul hw).neg).add
    (((((((((num57 O 216).mul (hq.pow 7)).mul (hj.pow 2)).mul ha).mul hk1).mul hk2).mul hk3).mul hz).mul hw))).add
    ((((((((((num57 O 192).mul (hq.pow 7)).mul hb).mul hk1).mul hk2).mul hk3).mul hz).mul hw).add
    ((((((((num57 O 72).mul (hq.pow 5)).mul hl).mul hk1).mul hk2).mul hk3).mul hz).mul hw)).add
    (((((num57 O 24).mul (hq.pow 4)).mul ha).mul (hk3.pow 2)).add
    (((((((num57 O 88).mul (hq.pow 3)).mul ha).mul (hk1.pow 2)).mul hk4).mul hz).mul hw)))))).add
    ((((((((((((num57 O 56).mul (hq.pow 7)).mul (hj.pow 2)).mul ha).mul (hk1.pow 2)).mul hk4).mul hz).mul hw).add
    ((((((((num57 O 48).mul (hq.pow 7)).mul hb).mul (hk1.pow 2)).mul hk4).mul hz).mul hw).add
    (((((((num57 O 24).mul (hq.pow 5)).mul hl).mul (hk1.pow 2)).mul hk4).mul hz).mul hw))).add
    (((((((num57 O 24).mul (hq.pow 4)).mul ha).mul hk2).mul hk4).mul hw).add
    (((((((((num57 O 708).mul (hq.pow 6)).mul hj).mul ha).mul (hk1.pow 4)).mul hj2).mul (hz.pow 3)).mul (hw.pow 2)).add
    ((((((((((num57 O 1272).mul (hq.pow 7)).mul hj).mul ha).mul (hk1.pow 2)).mul hk2).mul hj2).mul (hz.pow 2)).mul (hw.pow 2)).neg)))).add
    ((((((((((num57 O 156).mul (hq.pow 8)).mul hj).mul ha).mul (hk2.pow 2)).mul hj2).mul hz).mul (hw.pow 2)).add
    ((((((((((num57 O 168).mul (hq.pow 8)).mul hj).mul ha).mul hk1).mul hk3).mul hj2).mul hz).mul hw).add
    (((((((num57 O 436).mul (hq.pow 8)).mul ha).mul (hk1.pow 2)).mul (hj2.pow 2)).mul (hz.pow 2)).mul (hw.pow 2)))).add
    (((((((((num57 O 128).mul (hq.pow 12)).mul (hj.pow 2)).mul ha).mul (hk1.pow 2)).mul (hj2.pow 2)).mul (hz.pow 2)).mul (hw.pow 2)).add
    ((((((((num57 O 108).mul (hq.pow 12)).mul hb).mul (hk1.pow 2)).mul (hj2.pow 2)).mul (hz.pow 2)).mul (hw.pow 2)).add
    (((((((num57 O 60).mul (hq.pow 10)).mul hl).mul (hk1.pow 2)).mul (hj2.pow 2)).mul (hz.pow 2)).mul (hw.pow 2)))))).add
    ((((((((((num57 O 6).mul (hq.pow 9)).mul ha).mul hk2).mul (hj2.pow 2)).mul hz).mul (hw.pow 2)).add
    (((((((((num57 O 12).mul (hq.pow 13)).mul (hj.pow 2)).mul ha).mul hk2).mul (hj2.pow 2)).mul hz).mul (hw.pow 2)).add
    (((((((num57 O 12).mul (hq.pow 13)).mul hb).mul hk2).mul (hj2.pow 2)).mul hz).mul (hw.pow 2)))).add
    ((((((((num57 O 39).mul (hq.pow 14)).mul hj).mul ha).mul (hj2.pow 3)).mul hz).mul (hw.pow 2)).add
    ((((((((((num57 O 84).mul (hq.pow 7)).mul hj).mul ha).mul (hk1.pow 3)).mul hj3).mul (hz.pow 2)).mul hw).neg).add
    ((((((((((num57 O 12).mul (hq.pow 8)).mul hj).mul ha).mul hk1).mul hk2).mul hj3).mul hz).mul hw).neg)))).add
    ((((((((((num57 O 174).mul (hq.pow 9)).mul ha).mul hk1).mul hj2).mul hj3).mul hz).mul hw).add
    ((((((((((num57 O 42).mul (hq.pow 13)).mul (hj.pow 2)).mul ha).mul hk1).mul hj2).mul hj3).mul hz).mul hw).add
    ((((((((num57 O 36).mul (hq.pow 13)).mul hb).mul hk1).mul hj2).mul hj3).mul hz).mul hw))).add
    ((((((((((num57 O 18).mul (hq.pow 11)).mul hl).mul hk1).mul hj2).mul hj3).mul hz).mul hw).add
    ((((num57 O 6).mul (hq.pow 10)).mul ha).mul (hj3.pow 2))).add
    ((((((((((num57 O 12).mul (hq.pow 8)).mul hj).mul ha).mul (hk1.pow 2)).mul hj4).mul hz).mul hw).neg).add
    ((((((num57 O 6).mul (hq.pow 10)).mul ha).mul hj2).mul hj4).mul hw)))))))

end QSR.Integration.Ord.AxisField.Fast
