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

theorem expandPN1 (gx : GradeN1 O x y z η d 1 1 0 x) (gy : GradeN1 O x y z η d 1 1 0 y)
    (gv : GradeN1 O x y z η d 2 4 0 v)
    (gr : GradeN1 O x y z η d 1 2 0 R) (gs : GradeN1 O x y z η d 1 2 0 S)
    (dx : timeW1m η x=6*x^2-7*x*y+8*y^2+R) (dy : timeW1m η y=4*x*y-3*y^2+S) :
    GradeN1 O x y z η d 2 4 0 (pN1 η x y (v-2) - 16*S) := by
  have e0 := (((gx.mul gv).mul gv.rate).num 16).neg.lower (j:=2) (s:=4) (t:=0) (by decide) (by decide)
  have e1 := ((gx.mul gv.rate).num 32).lower (j:=2) (s:=4) (t:=0) (by decide) (by decide)
  have e2 := (((gy.mul gv).mul gv.rate).num 20).lower (j:=2) (s:=4) (t:=0) (by decide) (by decide)
  have e3 := ((gy.mul gv.rate).num 40).neg.lower (j:=2) (s:=4) (t:=0) (by decide) (by decide)
  have e4 := (((gv.pow 2).mul gs).num 4).lower (j:=2) (s:=4) (t:=0) (by decide) (by decide)
  have e5 := ((gv.mul gv.rate.rate).num 4).lower (j:=2) (s:=4) (t:=0) (by decide) (by decide)
  have e6 := ((gv.mul gs).num 16).neg.lower (j:=2) (s:=4) (t:=0) (by decide) (by decide)
  have e7 := ((gv.rate.pow 2).num 4).lower (j:=2) (s:=4) (t:=0) (by decide) (by decide)
  have e8 := (gv.rate.rate.num 8).neg.lower (j:=2) (s:=4) (t:=0) (by decide) (by decide)
  convert ((((e0.add e1).add (e2.add e3)).add ((e4.add e5).add (e6.add e7))).add e8) using 1
  simp only [pN1,vSuccN1,lSuccN1,vZeroN1,lZeroN1,dx,dy,timeAddW1m,timeSubW1m,timeMulW1m,
    timeNegW1m,timeHW1m,litW1m η 2,litW1m η 3,litW1m η 4,litW1m η 6,litW1m η 7,litW1m η 8,
    show timeW1m η 0=0 by simp [timeW1m],show timeW1m η 1=0 by simp [timeW1m],timePowW1m]
  norm_num
  <;> ring

end QSR.Integration.Ord.AxisField.Lower
