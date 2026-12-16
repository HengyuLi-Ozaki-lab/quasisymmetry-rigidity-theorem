import Coeff1D
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT SmallAB FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 640000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open SmallAC

variable {a c l D F N w t f y U : ResidueField O}

theorem difpJ (pc : Pair74 h O 1 1 c 0)
    (pl : Pair74 h O 1 1 l 0)
    (pD : Pair74 h O 1 1 D 0)
    (pF : Pair74 h O 1 1 F 0)
    (pN : Pair74 h O 1 1 N 0)
    (pw : Pair74 h O 1 1 w (-(w^2+c)))
    (pt : Pair74 h O 1 1 t f)
    (pf : Pair74 h O 1 1 f (w*f+F*(w^2+c))) :
    Pair74 h O 1 1 (pJ c l D F N w t f) (dJ c l D F w t f) := by
  unfold pJ
  convert ((diffs ((pc.times (((diffs ((diffs ((int h O 1 2).times pc) (square pw)).times (square pt)) ((((int h O 1 8).times pw).times pf).times pt)).add ((((int h O 1 3).times pF).times ((square pw).add pc)).times pt)).add (((((negPair74 (int h O 1 4)).times pc).times pl).add ((int h O 1 2).times pD)).times pt))).add (((diffs (((int h O 1 12).times pc).times pl) ((int h O 1 7).times pD)).times pf).times pw)) ((pF.times (((negPair74 pc).times pl).add ((int h O 1 2).times pD))).times (square pw))).add (pc.times pN)) using 1
  unfold dJ
  ring

theorem difcoefL (pa : Pair74 h O 1 1 a 0)
    (pc : Pair74 h O 1 1 c 0)
    (pl : Pair74 h O 1 1 l 0)
    (pD : Pair74 h O 1 1 D 0)
    (pF : Pair74 h O 1 1 F 0)
    (pU : Pair74 h O 1 1 U 0) :
    Pair74 h O 1 1 (coefL a c l D F U) 0 := by
  unfold coefL
  convert ((int h O 1 2).times (((diffs (((negPair74 (int h O 1 9)).times pD).add (((int h O 1 5).times pF).times pc)) ((int h O 1 12).times pU)).add pa).add (((int h O 1 15).times pc).times pl))) using 1
  simp

theorem difcoefM (co : ConstantsIn O) (pc : Pair74 h O 1 1 c 0)
    (pl : Pair74 h O 1 1 l 0)
    (pF : Pair74 h O 1 1 F 0)
    (pU : Pair74 h O 1 1 U 0) :
    Pair74 h O 1 1 (coefM c l F U) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  unfold coefM
  convert (divPair79 (negPair74 ((diffs (((int h O 1 5).times pF).times pc) ((int h O 1 4).times pU)).add (pc.times pl))) (int h O 1 2) (by norm_num)) using 1
  simp

theorem difcoefR (co : ConstantsIn O) (pa : Pair74 h O 1 1 a 0)
    (pc : Pair74 h O 1 1 c 0)
    (pl : Pair74 h O 1 1 l 0)
    (pD : Pair74 h O 1 1 D 0)
    (pF : Pair74 h O 1 1 F 0)
    (pN : Pair74 h O 1 1 N 0)
    (pU : Pair74 h O 1 1 U 0) :
    Pair74 h O 1 1 (coefR a c l D F N U) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  unfold coefR
  convert (divPair79 ((diffs (diffs ((((diffs (diffs (diffs (((((negPair74 (int h O 1 12)).times pD).times pF).times pc).add (((int h O 1 8).times pD).times pU)) (((int h O 1 2).times pD).times pa)) (((int h O 1 3).times (square pF)).times (square pc))) ((((int h O 1 6).times pF).times pU).times pc)).add ((((int h O 1 22).times pF).times (square pc)).times pl)).add (((int h O 1 4).times pN).times pc)).add ((int h O 1 12).times (square pU))) (((int h O 1 4).times pU).times pa)) ((((int h O 1 18).times pU).times pc).times pl)).add ((((int h O 1 4).times pa).times pc).times pl)) (int h O 1 2) (by norm_num)) using 1
  simp

theorem difcoefS (pc : Pair74 h O 1 1 c 0)
    (pl : Pair74 h O 1 1 l 0)
    (pD : Pair74 h O 1 1 D 0)
    (pF : Pair74 h O 1 1 F 0)
    (pN : Pair74 h O 1 1 N 0)
    (pU : Pair74 h O 1 1 U 0) :
    Pair74 h O 1 1 (coefS c l D F N U) 0 := by
  unfold coefS
  convert (pc.times (diffs ((((((int h O 1 2).times pD).times pU).add ((((int h O 1 3).times pF).times pU).times pc)).add (pN.times pc)).add ((int h O 1 2).times (square pU))) ((((int h O 1 4).times pU).times pc).times pl))) using 1
  simp

end QSR.Integration.Ord.AxisField.Lower.Bounded1
