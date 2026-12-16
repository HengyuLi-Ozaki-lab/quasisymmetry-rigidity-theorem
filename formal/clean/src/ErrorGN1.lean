import MainN1
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {O : ValuationSubring K} {x y z l a b : K} {n : ℕ}
variable {η w f g : K} {d i j p q t r s u : ℕ}
variable {v R S : K}

theorem expandGN1 (gx : GradeN1 O x y z η d 1 1 0 x) (gy : GradeN1 O x y z η d 1 1 0 y)
    (gv : GradeN1 O x y z η d 2 4 0 v)
    (gr : GradeN1 O x y z η d 1 2 0 R) (gs : GradeN1 O x y z η d 1 2 0 S)
    (dx : timeW1m η x=6*x^2-7*x*y+8*y^2+R) (dy : timeW1m η y=4*x*y-3*y^2+S) :
    GradeN1 O x y z η d 2 4 0 (gN1 η x y (v-2) + 384*R) := by
  have e0 := (((gx.mul (gv.pow 3)).mul gv.rate).num 144).neg.lower (j:=2) (s:=4) (t:=0) (by decide) (by decide)
  have e1 := (((gx.mul (gv.pow 2)).mul gv.rate).num 864).lower (j:=2) (s:=4) (t:=0) (by decide) (by decide)
  have e2 := (((gx.mul gv).mul gv.rate).num 1728).neg.lower (j:=2) (s:=4) (t:=0) (by decide) (by decide)
  have e3 := ((gx.mul gv.rate).num 1152).lower (j:=2) (s:=4) (t:=0) (by decide) (by decide)
  have e4 := (((gy.mul (gv.pow 3)).mul gv.rate).num 384).lower (j:=2) (s:=4) (t:=0) (by decide) (by decide)
  have e5 := (((gy.mul (gv.pow 2)).mul gv.rate).num 2304).neg.lower (j:=2) (s:=4) (t:=0) (by decide) (by decide)
  have e6 := (((gy.mul gv).mul gv.rate).num 4608).lower (j:=2) (s:=4) (t:=0) (by decide) (by decide)
  have e7 := ((gy.mul gv.rate).num 3072).neg.lower (j:=2) (s:=4) (t:=0) (by decide) (by decide)
  have e8 := (((gv.pow 4).mul gr).num 24).neg.lower (j:=2) (s:=4) (t:=0) (by decide) (by decide)
  have e9 := (((gv.pow 3).mul gr).num 192).lower (j:=2) (s:=4) (t:=0) (by decide) (by decide)
  have e10 := (((gv.pow 2).mul (gv.rate.pow 2)).num 192).lower (j:=2) (s:=4) (t:=0) (by decide) (by decide)
  have e11 := (((gv.pow 2).mul gr).num 576).neg.lower (j:=2) (s:=4) (t:=0) (by decide) (by decide)
  have e12 := ((gv.mul (gv.rate.pow 2)).num 768).neg.lower (j:=2) (s:=4) (t:=0) (by decide) (by decide)
  have e13 := ((gv.mul gr).num 768).lower (j:=2) (s:=4) (t:=0) (by decide) (by decide)
  have e14 := ((gv.rate.pow 2).num 768).lower (j:=2) (s:=4) (t:=0) (by decide) (by decide)
  convert ((((e0.add e1).add (e2.add e3)).add ((e4.add e5).add (e6.add e7))).add (((e8.add e9).add (e10.add e11)).add ((e12.add e13).add e14))) using 1
  simp only [gN1,vSuccN1,lSuccN1,vZeroN1,lZeroN1,dx,dy,timeAddW1m,timeSubW1m,timeMulW1m,
    timeNegW1m,timeHW1m,litW1m η 2,litW1m η 3,litW1m η 4,litW1m η 6,litW1m η 7,litW1m η 8,
    show timeW1m η 0=0 by simp [timeW1m],show timeW1m η 1=0 by simp [timeW1m],timePowW1m]
  norm_num
  <;> ring

end QSR.Integration.Ord.AxisField.Lower
