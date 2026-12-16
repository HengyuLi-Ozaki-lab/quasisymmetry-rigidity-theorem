import EnvTC
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTC
open FaceZ





variable {η z : K} {Z : ResidueField O}

theorem pickLo0 (s : Env O η z Z) :
    Gr O η z 4 2 (gLo0W0m s.a s.c s.l s.w s.p6 s.p7 s.p8 s.p9 s.p12 s.t s.x s.d s.f s.g s.v s.p s.q) 0 := by
  have lit := Gr.lit O η z
  have u := (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((lit 6).mul s.zn (s.gra.pow 10)).mul s.zn (s.grt.pow 14)).drop s.zn 17 16).sub
      (((((lit 24).mul s.zn (s.gra.pow 9)).mul s.zn s.grl).mul s.zn (s.grt.pow 12)).drop s.zn 15 14)).add
      (((((lit 55).mul s.zn (s.gra.pow 8)).mul s.zn s.grc).mul s.zn (s.grt.pow 10)).drop s.zn 13 12)).add
      (((((lit 12).mul s.zn (s.gra.pow 8)).mul s.zn s.grd).mul s.zn (s.grt.pow 10)).drop s.zn 11 12)).add
      (((((lit 36).mul s.zn (s.gra.pow 8)).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 10)).drop s.zn 13 12)).add
      (((((lit 30).mul s.zn (s.gra.pow 8)).mul s.zn s.grp6).mul s.zn (s.grt.pow 8)).drop s.zn 11 10)).sub
      (((((lit 21).mul s.zn (s.gra.pow 8)).mul s.zn (s.grt.pow 12)).mul s.zn s.grv).drop s.zn 14 13)).add
      (((((lit 95).mul s.zn (s.gra.pow 8)).mul s.zn (s.grt.pow 10)).mul s.zn (s.grw.pow 2)).drop s.zn 11 12)).sub
      ((((((lit 970).mul s.zn (s.gra.pow 8)).mul s.zn (s.grt.pow 10)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 11 12)).add
      (((((lit 3368).mul s.zn (s.gra.pow 8)).mul s.zn (s.grt.pow 10)).mul s.zn (s.grx.pow 2)).drop s.zn 11 12)).sub
      ((((((lit 149).mul s.zn (s.gra.pow 7)).mul s.zn s.grc).mul s.zn s.grl).mul s.zn (s.grt.pow 8)).drop s.zn 11 10)).sub
      ((((((lit 12).mul s.zn (s.gra.pow 7)).mul s.zn s.grd).mul s.zn s.grl).mul s.zn (s.grt.pow 8)).drop s.zn 9 10)).sub
      (((((lit 24).mul s.zn (s.gra.pow 7)).mul s.zn (s.grl.pow 3)).mul s.zn (s.grt.pow 8)).drop s.zn 11 10)).sub
      ((((((lit 60).mul s.zn (s.gra.pow 7)).mul s.zn s.grl).mul s.zn s.grp6).mul s.zn (s.grt.pow 6)).drop s.zn 9 8)).add
      ((((((lit 66).mul s.zn (s.gra.pow 7)).mul s.zn s.grl).mul s.zn (s.grt.pow 10)).mul s.zn s.grv).drop s.zn 12 11)).sub
      ((((((lit 262).mul s.zn (s.gra.pow 7)).mul s.zn s.grl).mul s.zn (s.grt.pow 8)).mul s.zn (s.grw.pow 2)).drop s.zn 9 10)).add
      (((((((lit 1784).mul s.zn (s.gra.pow 7)).mul s.zn s.grl).mul s.zn (s.grt.pow 8)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 9 10)).sub
      ((((((lit 3504).mul s.zn (s.gra.pow 7)).mul s.zn s.grl).mul s.zn (s.grt.pow 8)).mul s.zn (s.grx.pow 2)).drop s.zn 9 10)).add
      ((((((lit 27).mul s.zn (s.gra.pow 7)).mul s.zn s.grp7).mul s.zn (s.grt.pow 8)).mul s.zn s.grw).drop s.zn 10 10)).sub
      ((((((lit 558).mul s.zn (s.gra.pow 7)).mul s.zn s.grp7).mul s.zn (s.grt.pow 8)).mul s.zn s.grx).drop s.zn 10 10)).add
      (((((lit 212).mul s.zn (s.gra.pow 6)).mul s.zn (s.grc.pow 2)).mul s.zn (s.grt.pow 6)).drop s.zn 9 8)).add
      ((((((lit 788).mul s.zn (s.gra.pow 6)).mul s.zn s.grc).mul s.zn s.grd).mul s.zn (s.grt.pow 6)).drop s.zn 7 8)).add
      ((((((lit 136).mul s.zn (s.gra.pow 6)).mul s.zn s.grc).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 6)).drop s.zn 9 8)).add
      ((((((lit 100).mul s.zn (s.gra.pow 6)).mul s.zn s.grc).mul s.zn s.grp6).mul s.zn (s.grt.pow 4)).drop s.zn 7 6)).sub
      ((((((lit 12).mul s.zn (s.gra.pow 6)).mul s.zn s.grc).mul s.zn s.grp8).mul s.zn (s.grt.pow 8)).drop s.zn 11 10)).sub
      ((((((lit 144).mul s.zn (s.gra.pow 6)).mul s.zn s.grc).mul s.zn (s.grt.pow 8)).mul s.zn s.grv).drop s.zn 10 9)).sub
      ((((((lit 740).mul s.zn (s.gra.pow 6)).mul s.zn s.grc).mul s.zn (s.grt.pow 6)).mul s.zn (s.grw.pow 2)).drop s.zn 7 8)).add
      (((((((lit 6360).mul s.zn (s.gra.pow 6)).mul s.zn s.grc).mul s.zn (s.grt.pow 6)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 7 8)).sub
      ((((((lit 6224).mul s.zn (s.gra.pow 6)).mul s.zn s.grc).mul s.zn (s.grt.pow 6)).mul s.zn (s.grx.pow 2)).drop s.zn 7 8)).add
      (((((lit 4).mul s.zn (s.gra.pow 6)).mul s.zn s.grc).mul s.zn (s.grt.pow 4)).drop s.zn 7 6)).add
      (((((lit 576).mul s.zn (s.gra.pow 6)).mul s.zn (s.grd.pow 2)).mul s.zn (s.grt.pow 6)).drop s.zn 5 8)).add
      ((((((lit 12).mul s.zn (s.gra.pow 6)).mul s.zn s.grd).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 6)).drop s.zn 7 8)).add
      ((((((lit 216).mul s.zn (s.gra.pow 6)).mul s.zn s.grd).mul s.zn s.grp6).mul s.zn (s.grt.pow 4)).drop s.zn 5 6)).sub
      ((((((lit 1236).mul s.zn (s.gra.pow 6)).mul s.zn s.grd).mul s.zn (s.grt.pow 8)).mul s.zn s.grv).drop s.zn 8 9)).sub
      ((((((lit 776).mul s.zn (s.gra.pow 6)).mul s.zn s.grd).mul s.zn (s.grt.pow 6)).mul s.zn (s.grw.pow 2)).drop s.zn 5 8)).add
      (((((((lit 7688).mul s.zn (s.gra.pow 6)).mul s.zn s.grd).mul s.zn (s.grt.pow 6)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 5 8)).sub
      ((((((lit 6352).mul s.zn (s.gra.pow 6)).mul s.zn s.grd).mul s.zn (s.grt.pow 6)).mul s.zn (s.grx.pow 2)).drop s.zn 5 8)).sub
      (((((lit 276).mul s.zn (s.gra.pow 6)).mul s.zn s.grd).mul s.zn (s.grt.pow 4)).drop s.zn 5 6)).add
      ((((((lit 576).mul s.zn (s.gra.pow 6)).mul s.zn s.grf).mul s.zn (s.grt.pow 6)).mul s.zn s.grw).drop s.zn 5 8)).sub
      ((((((lit 1616).mul s.zn (s.gra.pow 6)).mul s.zn s.grf).mul s.zn (s.grt.pow 6)).mul s.zn s.grx).drop s.zn 5 8)).add
      (((((lit 144).mul s.zn (s.gra.pow 6)).mul s.zn s.grg).mul s.zn (s.grt.pow 6)).drop s.zn 5 8)).add
      (((((lit 6).mul s.zn (s.gra.pow 6)).mul s.zn (s.grl.pow 4)).mul s.zn (s.grt.pow 6)).drop s.zn 9 8)).add
      ((((((lit 30).mul s.zn (s.gra.pow 6)).mul s.zn (s.grl.pow 2)).mul s.zn s.grp6).mul s.zn (s.grt.pow 4)).drop s.zn 7 6)).sub
      ((((((lit 72).mul s.zn (s.gra.pow 6)).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 8)).mul s.zn s.grv).drop s.zn 10 9)).add
      ((((((lit 248).mul s.zn (s.gra.pow 6)).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 6)).mul s.zn (s.grw.pow 2)).drop s.zn 7 8)).sub
      (((((((lit 952).mul s.zn (s.gra.pow 6)).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 6)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 7 8)).add
      ((((((lit 1096).mul s.zn (s.gra.pow 6)).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 6)).mul s.zn (s.grx.pow 2)).drop s.zn 7 8)).sub
      (((((((lit 54).mul s.zn (s.gra.pow 6)).mul s.zn s.grl).mul s.zn s.grp7).mul s.zn (s.grt.pow 6)).mul s.zn s.grw).drop s.zn 8 8)).add
      (((((((lit 216).mul s.zn (s.gra.pow 6)).mul s.zn s.grl).mul s.zn s.grp7).mul s.zn (s.grt.pow 6)).mul s.zn s.grx).drop s.zn 8 8)).sub
      ((((((lit 372).mul s.zn (s.gra.pow 6)).mul s.zn s.grp).mul s.zn (s.grt.pow 8)).mul s.zn s.grw).drop s.zn 8 9)).add
      ((((((lit 1728).mul s.zn (s.gra.pow 6)).mul s.zn s.grp).mul s.zn (s.grt.pow 8)).mul s.zn s.grx).drop s.zn 8 9)).add
      (((((lit 72).mul s.zn (s.gra.pow 6)).mul s.zn s.grp12).mul s.zn (s.grt.pow 2)).drop s.zn 5 4)).add
      (((((lit 24).mul s.zn (s.gra.pow 6)).mul s.zn (s.grp6.pow 2)).mul s.zn (s.grt.pow 2)).drop s.zn 5 4)).add
      ((((((lit 54).mul s.zn (s.gra.pow 6)).mul s.zn s.grp6).mul s.zn (s.grt.pow 6)).mul s.zn s.grv).drop s.zn 8 7)).add
      ((((((lit 44).mul s.zn (s.gra.pow 6)).mul s.zn s.grp6).mul s.zn (s.grt.pow 4)).mul s.zn (s.grw.pow 2)).drop s.zn 5 6)).add
      (((((((lit 860).mul s.zn (s.gra.pow 6)).mul s.zn s.grp6).mul s.zn (s.grt.pow 4)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 5 6)).sub
      ((((((lit 856).mul s.zn (s.gra.pow 6)).mul s.zn s.grp6).mul s.zn (s.grt.pow 4)).mul s.zn (s.grx.pow 2)).drop s.zn 5 6)).sub
      (((((lit 192).mul s.zn (s.gra.pow 6)).mul s.zn s.grp6).mul s.zn (s.grt.pow 2)).drop s.zn 5 4)).add
      (((((lit 54).mul s.zn (s.gra.pow 6)).mul s.zn (s.grp7.pow 2)).mul s.zn (s.grt.pow 6)).drop s.zn 9 8)).sub
      (((((lit 192).mul s.zn (s.gra.pow 6)).mul s.zn s.grp9).mul s.zn (s.grt.pow 2)).drop s.zn 5 4)).sub
      (((((lit 12).mul s.zn (s.gra.pow 6)).mul s.zn s.grq).mul s.zn (s.grt.pow 8)).drop s.zn 8 9)).sub
      (((((lit 12).mul s.zn (s.gra.pow 6)).mul s.zn (s.grt.pow 10)).mul s.zn (s.grv.pow 2)).drop s.zn 11 10)).add
      ((((((lit 1224).mul s.zn (s.gra.pow 6)).mul s.zn (s.grt.pow 8)).mul s.zn s.grv).mul s.zn (s.grw.pow 2)).drop s.zn 8 9)).sub
      (((((((lit 9264).mul s.zn (s.gra.pow 6)).mul s.zn (s.grt.pow 8)).mul s.zn s.grv).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 8 9)).add
      ((((((lit 11728).mul s.zn (s.gra.pow 6)).mul s.zn (s.grt.pow 8)).mul s.zn s.grv).mul s.zn (s.grx.pow 2)).drop s.zn 8 9)).sub
      (((((lit 132).mul s.zn (s.gra.pow 6)).mul s.zn (s.grt.pow 6)).mul s.zn s.grv).drop s.zn 8 7)).sub
      (((((lit 984).mul s.zn (s.gra.pow 6)).mul s.zn (s.grt.pow 6)).mul s.zn (s.grw.pow 4)).drop s.zn 5 8)).add
      ((((((lit 6160).mul s.zn (s.gra.pow 6)).mul s.zn (s.grt.pow 6)).mul s.zn (s.grw.pow 3)).mul s.zn s.grx).drop s.zn 5 8)).add
      ((((((lit 1032).mul s.zn (s.gra.pow 6)).mul s.zn (s.grt.pow 6)).mul s.zn (s.grw.pow 2)).mul s.zn (s.grx.pow 2)).drop s.zn 5 8)).sub
      ((((((lit 16288).mul s.zn (s.gra.pow 6)).mul s.zn (s.grt.pow 6)).mul s.zn s.grw).mul s.zn (s.grx.pow 3)).drop s.zn 5 8)).add
      (((((lit 6528).mul s.zn (s.gra.pow 6)).mul s.zn (s.grt.pow 6)).mul s.zn (s.grx.pow 4)).drop s.zn 5 8)).sub
      (((((lit 76).mul s.zn (s.gra.pow 6)).mul s.zn (s.grt.pow 4)).mul s.zn (s.grw.pow 2)).drop s.zn 5 6))
  simpa only [Nat.cast_ofNat,Nat.cast_one,add_zero,zero_add,sub_zero,zero_sub,neg_zero,mul_zero] using u

theorem pickLo1 (s : Env O η z Z) :
    Gr O η z 4 2 (gLo1W0m s.a s.c s.l s.w s.p5 s.p6 s.p7 s.p8 s.p10 s.p13 s.t s.x s.d s.f s.g s.v s.p s.q) 0 := by
  have lit := Gr.lit O η z
  have u := (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((lit 148).neg.mul s.zn (s.gra.pow 6)).mul s.zn (s.grt.pow 4)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 5 6).add
      (((((lit 1088).mul s.zn (s.gra.pow 6)).mul s.zn (s.grt.pow 4)).mul s.zn (s.grx.pow 2)).drop s.zn 5 6)).sub
      ((((lit 24).mul s.zn (s.gra.pow 6)).mul s.zn (s.grt.pow 2)).drop s.zn 5 4)).sub
      ((((((lit 379).mul s.zn (s.gra.pow 5)).mul s.zn (s.grc.pow 2)).mul s.zn s.grl).mul s.zn (s.grt.pow 4)).drop s.zn 7 6)).sub
      (((((((lit 480).mul s.zn (s.gra.pow 5)).mul s.zn s.grc).mul s.zn s.grd).mul s.zn s.grl).mul s.zn (s.grt.pow 4)).drop s.zn 5 6)).sub
      ((((((lit 45).mul s.zn (s.gra.pow 5)).mul s.zn s.grc).mul s.zn (s.grl.pow 3)).mul s.zn (s.grt.pow 4)).drop s.zn 7 6)).sub
      (((((((lit 60).mul s.zn (s.gra.pow 5)).mul s.zn s.grc).mul s.zn s.grl).mul s.zn s.grp6).mul s.zn (s.grt.pow 2)).drop s.zn 5 4)).add
      (((((((lit 24).mul s.zn (s.gra.pow 5)).mul s.zn s.grc).mul s.zn s.grl).mul s.zn s.grp8).mul s.zn (s.grt.pow 6)).drop s.zn 9 8)).add
      (((((((lit 367).mul s.zn (s.gra.pow 5)).mul s.zn s.grc).mul s.zn s.grl).mul s.zn (s.grt.pow 6)).mul s.zn s.grv).drop s.zn 8 7)).add
      (((((((lit 1136).mul s.zn (s.gra.pow 5)).mul s.zn s.grc).mul s.zn s.grl).mul s.zn (s.grt.pow 4)).mul s.zn (s.grw.pow 2)).drop s.zn 5 6)).sub
      ((((((((lit 6200).mul s.zn (s.gra.pow 5)).mul s.zn s.grc).mul s.zn s.grl).mul s.zn (s.grt.pow 4)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 5 6)).add
      (((((((lit 3852).mul s.zn (s.gra.pow 5)).mul s.zn s.grc).mul s.zn s.grl).mul s.zn (s.grt.pow 4)).mul s.zn (s.grx.pow 2)).drop s.zn 5 6)).add
      ((((((lit 24).mul s.zn (s.gra.pow 5)).mul s.zn s.grc).mul s.zn s.grl).mul s.zn (s.grt.pow 2)).drop s.zn 5 4)).add
      ((((((lit 52).mul s.zn (s.gra.pow 5)).mul s.zn s.grc).mul s.zn s.grp5).mul s.zn (s.grt.pow 2)).drop s.zn 5 4)).sub
      (((((((lit 759).mul s.zn (s.gra.pow 5)).mul s.zn s.grc).mul s.zn s.grp7).mul s.zn (s.grt.pow 4)).mul s.zn s.grw).drop s.zn 6 6)).add
      (((((((lit 1344).mul s.zn (s.gra.pow 5)).mul s.zn s.grc).mul s.zn s.grp7).mul s.zn (s.grt.pow 4)).mul s.zn s.grx).drop s.zn 6 6)).sub
      ((((((lit 240).mul s.zn (s.gra.pow 5)).mul s.zn (s.grd.pow 2)).mul s.zn s.grl).mul s.zn (s.grt.pow 4)).drop s.zn 3 6)).sub
      ((((((lit 12).mul s.zn (s.gra.pow 5)).mul s.zn s.grd).mul s.zn (s.grl.pow 3)).mul s.zn (s.grt.pow 4)).drop s.zn 5 6)).sub
      (((((((lit 96).mul s.zn (s.gra.pow 5)).mul s.zn s.grd).mul s.zn s.grl).mul s.zn s.grp6).mul s.zn (s.grt.pow 2)).drop s.zn 3 4)).add
      (((((((lit 312).mul s.zn (s.gra.pow 5)).mul s.zn s.grd).mul s.zn s.grl).mul s.zn (s.grt.pow 6)).mul s.zn s.grv).drop s.zn 6 7)).add
      (((((((lit 2040).mul s.zn (s.gra.pow 5)).mul s.zn s.grd).mul s.zn s.grl).mul s.zn (s.grt.pow 4)).mul s.zn (s.grw.pow 2)).drop s.zn 3 6)).sub
      ((((((((lit 8080).mul s.zn (s.gra.pow 5)).mul s.zn s.grd).mul s.zn s.grl).mul s.zn (s.grt.pow 4)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 3 6)).add
      (((((((lit 5776).mul s.zn (s.gra.pow 5)).mul s.zn s.grd).mul s.zn s.grl).mul s.zn (s.grt.pow 4)).mul s.zn (s.grx.pow 2)).drop s.zn 3 6)).add
      ((((((lit 144).mul s.zn (s.gra.pow 5)).mul s.zn s.grd).mul s.zn s.grl).mul s.zn (s.grt.pow 2)).drop s.zn 3 4)).sub
      (((((((lit 1188).mul s.zn (s.gra.pow 5)).mul s.zn s.grd).mul s.zn s.grp7).mul s.zn (s.grt.pow 4)).mul s.zn s.grw).drop s.zn 4 6)).add
      (((((((lit 1848).mul s.zn (s.gra.pow 5)).mul s.zn s.grd).mul s.zn s.grp7).mul s.zn (s.grt.pow 4)).mul s.zn s.grx).drop s.zn 4 6)).sub
      (((((((lit 72).mul s.zn (s.gra.pow 5)).mul s.zn s.grf).mul s.zn s.grl).mul s.zn (s.grt.pow 4)).mul s.zn s.grw).drop s.zn 3 6)).add
      (((((((lit 240).mul s.zn (s.gra.pow 5)).mul s.zn s.grf).mul s.zn s.grl).mul s.zn (s.grt.pow 4)).mul s.zn s.grx).drop s.zn 3 6)).sub
      ((((((lit 144).mul s.zn (s.gra.pow 5)).mul s.zn s.grf).mul s.zn s.grp7).mul s.zn (s.grt.pow 4)).drop s.zn 4 6)).sub
      ((((((lit 48).mul s.zn (s.gra.pow 5)).mul s.zn s.grg).mul s.zn s.grl).mul s.zn (s.grt.pow 4)).drop s.zn 3 6)).add
      ((((((lit 30).mul s.zn (s.gra.pow 5)).mul s.zn (s.grl.pow 3)).mul s.zn (s.grt.pow 6)).mul s.zn s.grv).drop s.zn 8 7)).sub
      ((((((lit 90).mul s.zn (s.gra.pow 5)).mul s.zn (s.grl.pow 3)).mul s.zn (s.grt.pow 4)).mul s.zn (s.grw.pow 2)).drop s.zn 5 6)).add
      (((((((lit 144).mul s.zn (s.gra.pow 5)).mul s.zn (s.grl.pow 3)).mul s.zn (s.grt.pow 4)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 5 6)).sub
      ((((((lit 48).mul s.zn (s.gra.pow 5)).mul s.zn (s.grl.pow 3)).mul s.zn (s.grt.pow 4)).mul s.zn (s.grx.pow 2)).drop s.zn 5 6)).add
      (((((((lit 27).mul s.zn (s.gra.pow 5)).mul s.zn (s.grl.pow 2)).mul s.zn s.grp7).mul s.zn (s.grt.pow 4)).mul s.zn s.grw).drop s.zn 6 6)).sub
      (((((((lit 54).mul s.zn (s.gra.pow 5)).mul s.zn (s.grl.pow 2)).mul s.zn s.grp7).mul s.zn (s.grt.pow 4)).mul s.zn s.grx).drop s.zn 6 6)).add
      (((((((lit 558).mul s.zn (s.gra.pow 5)).mul s.zn s.grl).mul s.zn s.grp).mul s.zn (s.grt.pow 6)).mul s.zn s.grw).drop s.zn 6 7)).sub
      (((((((lit 1624).mul s.zn (s.gra.pow 5)).mul s.zn s.grl).mul s.zn s.grp).mul s.zn (s.grt.pow 6)).mul s.zn s.grx).drop s.zn 6 7)).sub
      (((((((lit 72).mul s.zn (s.gra.pow 5)).mul s.zn s.grl).mul s.zn s.grp6).mul s.zn (s.grt.pow 4)).mul s.zn s.grv).drop s.zn 6 5)).add
      (((((((lit 96).mul s.zn (s.gra.pow 5)).mul s.zn s.grl).mul s.zn s.grp6).mul s.zn (s.grt.pow 2)).mul s.zn (s.grw.pow 2)).drop s.zn 3 4)).sub
      ((((((((lit 576).mul s.zn (s.gra.pow 5)).mul s.zn s.grl).mul s.zn s.grp6).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 3 4)).add
      (((((((lit 336).mul s.zn (s.gra.pow 5)).mul s.zn s.grl).mul s.zn s.grp6).mul s.zn (s.grt.pow 2)).mul s.zn (s.grx.pow 2)).drop s.zn 3 4)).add
      (((((lit 36).mul s.zn (s.gra.pow 5)).mul s.zn s.grl).mul s.zn s.grp6).drop s.zn 3 2)).add
      ((((((lit 36).mul s.zn (s.gra.pow 5)).mul s.zn s.grl).mul s.zn s.grq).mul s.zn (s.grt.pow 6)).drop s.zn 6 7)).sub
      ((((((lit 18).mul s.zn (s.gra.pow 5)).mul s.zn s.grl).mul s.zn (s.grt.pow 8)).mul s.zn (s.grv.pow 2)).drop s.zn 9 8)).sub
      (((((((lit 1786).mul s.zn (s.gra.pow 5)).mul s.zn s.grl).mul s.zn (s.grt.pow 6)).mul s.zn s.grv).mul s.zn (s.grw.pow 2)).drop s.zn 6 7)).add
      ((((((((lit 6828).mul s.zn (s.gra.pow 5)).mul s.zn s.grl).mul s.zn (s.grt.pow 6)).mul s.zn s.grv).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 6 7)).sub
      (((((((lit 3336).mul s.zn (s.gra.pow 5)).mul s.zn s.grl).mul s.zn (s.grt.pow 6)).mul s.zn s.grv).mul s.zn (s.grx.pow 2)).drop s.zn 6 7)).add
      ((((((lit 192).mul s.zn (s.gra.pow 5)).mul s.zn s.grl).mul s.zn (s.grt.pow 4)).mul s.zn s.grv).drop s.zn 6 5)).add
      ((((((lit 1376).mul s.zn (s.gra.pow 5)).mul s.zn s.grl).mul s.zn (s.grt.pow 4)).mul s.zn (s.grw.pow 4)).drop s.zn 3 6)).sub
      (((((((lit 4032).mul s.zn (s.gra.pow 5)).mul s.zn s.grl).mul s.zn (s.grt.pow 4)).mul s.zn (s.grw.pow 3)).mul s.zn s.grx).drop s.zn 3 6)).sub
      (((((((lit 4520).mul s.zn (s.gra.pow 5)).mul s.zn s.grl).mul s.zn (s.grt.pow 4)).mul s.zn (s.grw.pow 2)).mul s.zn (s.grx.pow 2)).drop s.zn 3 6)).add
      (((((((lit 11776).mul s.zn (s.gra.pow 5)).mul s.zn s.grl).mul s.zn (s.grt.pow 4)).mul s.zn s.grw).mul s.zn (s.grx.pow 3)).drop s.zn 3 6)).sub
      ((((((lit 5248).mul s.zn (s.gra.pow 5)).mul s.zn s.grl).mul s.zn (s.grt.pow 4)).mul s.zn (s.grx.pow 4)).drop s.zn 3 6)).sub
      ((((((lit 156).mul s.zn (s.gra.pow 5)).mul s.zn s.grl).mul s.zn (s.grt.pow 2)).mul s.zn (s.grw.pow 2)).drop s.zn 3 4)).add
      (((((((lit 528).mul s.zn (s.gra.pow 5)).mul s.zn s.grl).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 3 4)).sub
      ((((((lit 144).mul s.zn (s.gra.pow 5)).mul s.zn s.grl).mul s.zn (s.grt.pow 2)).mul s.zn (s.grx.pow 2)).drop s.zn 3 4)).add
      ((((lit 96).mul s.zn (s.gra.pow 5)).mul s.zn s.grl).drop s.zn 3 2)).sub
      ((((((lit 90).mul s.zn (s.gra.pow 5)).mul s.zn s.grp).mul s.zn s.grp7).mul s.zn (s.grt.pow 6)).drop s.zn 7 7)).sub
      ((((((lit 216).mul s.zn (s.gra.pow 5)).mul s.zn s.grp10).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).drop s.zn 4 4)).add
      ((((((lit 432).mul s.zn (s.gra.pow 5)).mul s.zn s.grp10).mul s.zn (s.grt.pow 2)).mul s.zn s.grx).drop s.zn 4 4)).add
      ((((((lit 72).mul s.zn (s.gra.pow 5)).mul s.zn s.grp13).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).drop s.zn 4 4)).sub
      ((((((lit 144).mul s.zn (s.gra.pow 5)).mul s.zn s.grp13).mul s.zn (s.grt.pow 2)).mul s.zn s.grx).drop s.zn 4 4)).sub
      (((((lit 12).mul s.zn (s.gra.pow 5)).mul s.zn s.grp5).mul s.zn s.grp6).drop s.zn 3 2)).sub
      ((((((lit 28).mul s.zn (s.gra.pow 5)).mul s.zn s.grp5).mul s.zn (s.grt.pow 2)).mul s.zn (s.grw.pow 2)).drop s.zn 3 4)).add
      (((((((lit 56).mul s.zn (s.gra.pow 5)).mul s.zn s.grp5).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 3 4)).sub
      (((((((lit 396).mul s.zn (s.gra.pow 5)).mul s.zn s.grp6).mul s.zn s.grp7).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).drop s.zn 4 4)).add
      (((((((lit 288).mul s.zn (s.gra.pow 5)).mul s.zn s.grp6).mul s.zn s.grp7).mul s.zn (s.grt.pow 2)).mul s.zn s.grx).drop s.zn 4 4)).add
      (((((((lit 1161).mul s.zn (s.gra.pow 5)).mul s.zn s.grp7).mul s.zn (s.grt.pow 6)).mul s.zn s.grv).mul s.zn s.grw).drop s.zn 7 7)).sub
      (((((((lit 2400).mul s.zn (s.gra.pow 5)).mul s.zn s.grp7).mul s.zn (s.grt.pow 6)).mul s.zn s.grv).mul s.zn s.grx).drop s.zn 7 7)).sub
      ((((((lit 816).mul s.zn (s.gra.pow 5)).mul s.zn s.grp7).mul s.zn (s.grt.pow 4)).mul s.zn (s.grw.pow 3)).drop s.zn 4 6)).add
      (((((((lit 912).mul s.zn (s.gra.pow 5)).mul s.zn s.grp7).mul s.zn (s.grt.pow 4)).mul s.zn (s.grw.pow 2)).mul s.zn s.grx).drop s.zn 4 6))
  simpa only [Nat.cast_ofNat,Nat.cast_one,add_zero,zero_add,sub_zero,zero_sub,neg_zero,mul_zero] using u

end CommonTC
end QSR.Integration.Ord.AxisField.Lower
