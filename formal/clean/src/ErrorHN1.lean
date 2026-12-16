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

theorem expandHN1 (gx : GradeN1 O x y z η d 1 1 0 x) (gy : GradeN1 O x y z η d 1 1 0 y)
    (gz : GradeN1 O x y z η d 2 4 0 z) (gw : GradeN1 O x y z η d 0 0 1 w)
    (gv : GradeN1 O x y z η d 2 4 0 v)
    (gr : GradeN1 O x y z η d 2 4 0 R) (gs : GradeN1 O x y z η d 2 4 0 S)
    (dx : timeW1m η x=6*x^2-7*x*y+8*y^2+R) (dy : timeW1m η y=4*x*y-3*y^2+S) :
    GradeN1 O x y z η d 2 6 0 (hN1 η x y z w (v-2)+96*markW1m x y z w) := by
  have e0 := (((gx.pow 4).mul gv).num 23040).lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e1 := ((((gx.pow 3).mul gy).mul gv).num 80640).neg.lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e2 := (((gx.pow 3).mul gv.rate).num 1920).lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e3 := ((((gx.pow 2).mul (gy.pow 2)).mul gv).num 170304).lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e4 := ((((gx.pow 2).mul gy).mul gv.rate).num 5376).neg.lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e5 := ((((gx.pow 2).mul gv).mul gr).num 5760).lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e6 := ((((gx.pow 2).mul gv).mul gs).num 4800).neg.lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e7 := (((gx.pow 2).mul gr).num 11520).neg.lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e8 := (((gx.pow 2).mul gs).num 9600).lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e9 := (((gx.mul (gy.pow 3)).mul gv).num 169392).neg.lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e10 := (((gx.mul (gy.pow 2)).mul gv.rate).num 8592).lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e11 := ((((gx.mul gy).mul gv).mul gr).num 10080).neg.lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e12 := ((((gx.mul gy).mul gv).mul gs).num 14928).lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e13 := (((gx.mul gy).mul gr).num 20160).lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e14 := (((gx.mul gy).mul gs).num 29856).neg.lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e15 := (((gx.mul gv).mul gs.rate).num 336).neg.lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e16 := (((gx.mul gv.rate).mul gr).num 288).lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e17 := (((gx.mul gv.rate).mul gs).num 480).neg.lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e18 := ((gx.mul gv.rate.rate.rate).num 48).neg.lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e19 := ((gx.mul gs.rate).num 672).lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e20 := (((gy.pow 4).mul gv).num 81024).lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e21 := (((gy.pow 3).mul gv.rate).num 4992).neg.lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e22 := ((((gy.pow 2).mul gv).mul gr).num 9840).lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e23 := ((((gy.pow 2).mul gv).mul gs).num 13440).neg.lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e24 := (((gy.pow 2).mul gv.rate.rate).num 384).neg.lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e25 := (((gy.pow 2).mul gr).num 19680).neg.lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e26 := (((gy.pow 2).mul gs).num 26880).lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e27 := ((((gy.mul gz).mul gw).mul (gv.pow 3)).num 156).lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e28 := ((((gy.mul gz).mul gw).mul (gv.pow 2)).num 936).neg.lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e29 := ((((gy.mul gz).mul gw).mul gv).num 1872).lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e30 := (((gy.mul gv).mul gs.rate).num 768).lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e31 := (((gy.mul gv.rate).mul gr).num 336).neg.lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e32 := (((gy.mul gv.rate).mul gs).num 768).lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e33 := ((gy.mul gs.rate).num 1536).neg.lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e34 := ((((gz.mul gw).mul (gv.pow 2)).mul gv.rate).num 156).lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e35 := ((((gz.mul gw).mul gv).mul gv.rate).num 624).neg.lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e36 := (((gz.mul gw).mul gv.rate).num 624).lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e37 := ((gz.mul (gv.pow 4)).num 60).lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e38 := ((gz.mul (gv.pow 3)).num 480).neg.lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e39 := ((gz.mul (gv.pow 2)).num 1440).lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e40 := ((gz.mul gv).num 1920).neg.lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e41 := ((gv.mul (gr.pow 2)).num 288).lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e42 := (((gv.mul gr).mul gs).num 528).neg.lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e43 := ((gv.mul gr.rate.rate).num 48).lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e44 := ((gv.mul (gs.pow 2)).num 768).lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e45 := ((gv.rate.mul gr.rate).num 48).lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e46 := ((gv.rate.rate.mul gr).num 48).neg.lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e47 := ((gr.pow 2).num 576).neg.lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e48 := ((gr.mul gs).num 1056).lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e49 := (gr.rate.rate.num 96).neg.lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  have e50 := ((gs.pow 2).num 1536).neg.lower (j:=2) (s:=6) (t:=0) (by decide) (by decide)
  convert ((((((e0.add e1).add (e2.add e3)).add ((e4.add e5).add (e6.add e7))).add (((e8.add e9).add (e10.add e11)).add ((e12.add e13).add (e14.add e15)))).add ((((e16.add e17).add (e18.add e19)).add ((e20.add e21).add (e22.add e23))).add (((e24.add e25).add (e26.add e27)).add ((e28.add e29).add (e30.add e31))))).add (((((e32.add e33).add (e34.add e35)).add ((e36.add e37).add (e38.add e39))).add (((e40.add e41).add (e42.add e43)).add ((e44.add e45).add (e46.add e47)))).add ((e48.add e49).add e50))) using 1
  simp only [hN1,vSuccN1,lSuccN1,vZeroN1,lZeroN1,fastW1k,markW1m,face0W1l,dx,dy,timeAddW1m,timeSubW1m,timeMulW1m,
    timeNegW1m,timeHW1m,litW1m η 2,litW1m η 3,litW1m η 4,litW1m η 6,litW1m η 7,litW1m η 8,
    show timeW1m η 0=0 by simp [timeW1m],show timeW1m η 1=0 by simp [timeW1m],timePowW1m]
  norm_num
  <;> ring

end QSR.Integration.Ord.AxisField.Lower
