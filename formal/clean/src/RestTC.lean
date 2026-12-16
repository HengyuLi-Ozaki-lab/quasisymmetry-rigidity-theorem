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

theorem pickLeft (s : Env O η z Z) :
    Gr O η z 4 2 (s.t^2*gLeftW0m s.a s.l s.w s.x s.d s.f s.g s.v s.p s.q s.r) 0 := by
  have lit := Gr.lit O η z
  have u := ((s.grt.pow 2).mul s.zn (((((((((((((((((((((((((((((((((((((lit 768).neg.mul s.zn (s.gra.pow 3)).mul s.zn (s.grd.pow 2)).mul s.zn s.grl).mul s.zn s.grv).drop s.zn 0 3).add
      (((((((lit 288).mul s.zn (s.gra.pow 3)).mul s.zn s.grd).mul s.zn s.grl).mul s.zn s.grp).mul s.zn s.grw).drop s.zn 0 3)).sub
      (((((((lit 288).mul s.zn (s.gra.pow 3)).mul s.zn s.grd).mul s.zn s.grl).mul s.zn s.grp).mul s.zn s.grx).drop s.zn 0 3)).sub
      ((((((lit 48).mul s.zn (s.gra.pow 3)).mul s.zn s.grd).mul s.zn s.grl).mul s.zn s.grq).drop s.zn 0 3)).add
      (((((((lit 360).mul s.zn (s.gra.pow 3)).mul s.zn s.grd).mul s.zn s.grl).mul s.zn s.grv).mul s.zn (s.grw.pow 2)).drop s.zn 0 3)).sub
      ((((((((lit 4512).mul s.zn (s.gra.pow 3)).mul s.zn s.grd).mul s.zn s.grl).mul s.zn s.grv).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 0 3)).add
      (((((((lit 2688).mul s.zn (s.gra.pow 3)).mul s.zn s.grd).mul s.zn s.grl).mul s.zn s.grv).mul s.zn (s.grx.pow 2)).drop s.zn 0 3)).add
      ((((((lit 48).mul s.zn (s.gra.pow 3)).mul s.zn s.grf).mul s.zn s.grl).mul s.zn s.grp).drop s.zn 0 3)).add
      (((((((lit 888).mul s.zn (s.gra.pow 3)).mul s.zn s.grf).mul s.zn s.grl).mul s.zn s.grv).mul s.zn s.grw).drop s.zn 0 3)).sub
      (((((((lit 960).mul s.zn (s.gra.pow 3)).mul s.zn s.grf).mul s.zn s.grl).mul s.zn s.grv).mul s.zn s.grx).drop s.zn 0 3)).add
      ((((((lit 48).mul s.zn (s.gra.pow 3)).mul s.zn s.grg).mul s.zn s.grl).mul s.zn s.grv).drop s.zn 0 3)).add
      (((((((lit 360).mul s.zn (s.gra.pow 3)).mul s.zn s.grl).mul s.zn s.grp).mul s.zn (s.grw.pow 2)).mul s.zn s.grx).drop s.zn 0 3)).sub
      (((((((lit 648).mul s.zn (s.gra.pow 3)).mul s.zn s.grl).mul s.zn s.grp).mul s.zn s.grw).mul s.zn (s.grx.pow 2)).drop s.zn 0 3)).add
      ((((((lit 192).mul s.zn (s.gra.pow 3)).mul s.zn s.grl).mul s.zn s.grp).mul s.zn (s.grx.pow 3)).drop s.zn 0 3)).add
      ((((((lit 72).mul s.zn (s.gra.pow 3)).mul s.zn s.grl).mul s.zn s.grq).mul s.zn (s.grw.pow 2)).drop s.zn 0 3)).sub
      (((((((lit 312).mul s.zn (s.gra.pow 3)).mul s.zn s.grl).mul s.zn s.grq).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 0 3)).add
      ((((((lit 192).mul s.zn (s.gra.pow 3)).mul s.zn s.grl).mul s.zn s.grq).mul s.zn (s.grx.pow 2)).drop s.zn 0 3)).add
      ((((((lit 48).mul s.zn (s.gra.pow 3)).mul s.zn s.grl).mul s.zn s.grr).mul s.zn s.grw).drop s.zn 0 3)).sub
      ((((((lit 48).mul s.zn (s.gra.pow 3)).mul s.zn s.grl).mul s.zn s.grr).mul s.zn s.grx).drop s.zn 0 3)).sub
      ((((((lit 480).mul s.zn (s.gra.pow 3)).mul s.zn s.grl).mul s.zn s.grv).mul s.zn (s.grw.pow 4)).drop s.zn 0 3)).sub
      (((((((lit 1920).mul s.zn (s.gra.pow 3)).mul s.zn s.grl).mul s.zn s.grv).mul s.zn (s.grw.pow 3)).mul s.zn s.grx).drop s.zn 0 3)).add
      (((((((lit 936).mul s.zn (s.gra.pow 3)).mul s.zn s.grl).mul s.zn s.grv).mul s.zn (s.grw.pow 2)).mul s.zn (s.grx.pow 2)).drop s.zn 0 3)).add
      (((((((lit 1968).mul s.zn (s.gra.pow 3)).mul s.zn s.grl).mul s.zn s.grv).mul s.zn s.grw).mul s.zn (s.grx.pow 3)).drop s.zn 0 3)).sub
      ((((((lit 768).mul s.zn (s.gra.pow 3)).mul s.zn s.grl).mul s.zn s.grv).mul s.zn (s.grx.pow 4)).drop s.zn 0 3)).add
      ((((((lit 48).mul s.zn s.gra).mul s.zn s.grd).mul s.zn s.grl).mul s.zn (s.grv.pow 3)).drop s.zn 0 1)).sub
      ((((((lit 264).mul s.zn s.gra).mul s.zn s.grl).mul s.zn (s.grp.pow 2)).mul s.zn s.grv).drop s.zn 0 1)).sub
      (((((((lit 474).mul s.zn s.gra).mul s.zn s.grl).mul s.zn s.grp).mul s.zn (s.grv.pow 2)).mul s.zn s.grw).drop s.zn 0 1)).add
      (((((((lit 672).mul s.zn s.gra).mul s.zn s.grl).mul s.zn s.grp).mul s.zn (s.grv.pow 2)).mul s.zn s.grx).drop s.zn 0 1)).sub
      ((((((lit 192).mul s.zn s.gra).mul s.zn s.grl).mul s.zn s.grq).mul s.zn (s.grv.pow 2)).drop s.zn 0 1)).add
      ((((((lit 18).mul s.zn s.gra).mul s.zn s.grl).mul s.zn (s.grv.pow 3)).mul s.zn (s.grw.pow 2)).drop s.zn 0 1)).add
      (((((((lit 108).mul s.zn s.gra).mul s.zn s.grl).mul s.zn (s.grv.pow 3)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 0 1)).sub
      ((((((lit 192).mul s.zn s.gra).mul s.zn s.grl).mul s.zn (s.grv.pow 3)).mul s.zn (s.grx.pow 2)).drop s.zn 0 1)))
  simpa only [Nat.cast_ofNat,Nat.cast_one,add_zero,zero_add,sub_zero,zero_sub,neg_zero,mul_zero] using u

theorem pickRight (s : Env O η z Z) :
    Gr O η z 4 2 (s.t^4*gRightW0m s.a s.w s.x s.d s.f s.g s.v s.p s.q s.r) 0 := by
  have lit := Gr.lit O η z
  have u := ((s.grt.pow 4).mul s.zn ((((((((((((((((((((((((((((((((((((((lit 6336).mul s.zn (s.gra.pow 4)).mul s.zn (s.grd.pow 2)).mul s.zn s.grv).drop s.zn 2 5).sub
      ((((((lit 2088).mul s.zn (s.gra.pow 4)).mul s.zn s.grd).mul s.zn s.grp).mul s.zn s.grw).drop s.zn 2 5)).add
      ((((((lit 688).mul s.zn (s.gra.pow 4)).mul s.zn s.grd).mul s.zn s.grp).mul s.zn s.grx).drop s.zn 2 5)).add
      (((((lit 480).mul s.zn (s.gra.pow 4)).mul s.zn s.grd).mul s.zn s.grq).drop s.zn 2 5)).add
      ((((((lit 5680).mul s.zn (s.gra.pow 4)).mul s.zn s.grd).mul s.zn s.grv).mul s.zn (s.grw.pow 2)).drop s.zn 2 5)).add
      (((((((lit 30400).mul s.zn (s.gra.pow 4)).mul s.zn s.grd).mul s.zn s.grv).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 2 5)).sub
      ((((((lit 22224).mul s.zn (s.gra.pow 4)).mul s.zn s.grd).mul s.zn s.grv).mul s.zn (s.grx.pow 2)).drop s.zn 2 5)).sub
      (((((lit 144).mul s.zn (s.gra.pow 4)).mul s.zn s.grf).mul s.zn s.grp).drop s.zn 2 5)).sub
      ((((((lit 3552).mul s.zn (s.gra.pow 4)).mul s.zn s.grf).mul s.zn s.grv).mul s.zn s.grw).drop s.zn 2 5)).add
      ((((((lit 3680).mul s.zn (s.gra.pow 4)).mul s.zn s.grf).mul s.zn s.grv).mul s.zn s.grx).drop s.zn 2 5)).sub
      (((((lit 144).mul s.zn (s.gra.pow 4)).mul s.zn s.grg).mul s.zn s.grv).drop s.zn 2 5)).sub
      (((((lit 656).mul s.zn (s.gra.pow 4)).mul s.zn s.grp).mul s.zn (s.grw.pow 3)).drop s.zn 2 5)).sub
      ((((((lit 4512).mul s.zn (s.gra.pow 4)).mul s.zn s.grp).mul s.zn (s.grw.pow 2)).mul s.zn s.grx).drop s.zn 2 5)).add
      ((((((lit 2688).mul s.zn (s.gra.pow 4)).mul s.zn s.grp).mul s.zn s.grw).mul s.zn (s.grx.pow 2)).drop s.zn 2 5)).sub
      (((((lit 608).mul s.zn (s.gra.pow 4)).mul s.zn s.grp).mul s.zn (s.grx.pow 3)).drop s.zn 2 5)).add
      (((((lit 184).mul s.zn (s.gra.pow 4)).mul s.zn s.grq).mul s.zn (s.grw.pow 2)).drop s.zn 2 5)).add
      ((((((lit 1376).mul s.zn (s.gra.pow 4)).mul s.zn s.grq).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 2 5)).sub
      (((((lit 656).mul s.zn (s.gra.pow 4)).mul s.zn s.grq).mul s.zn (s.grx.pow 2)).drop s.zn 2 5)).sub
      (((((lit 72).mul s.zn (s.gra.pow 4)).mul s.zn s.grr).mul s.zn s.grw).drop s.zn 2 5)).add
      (((((lit 16).mul s.zn (s.gra.pow 4)).mul s.zn s.grr).mul s.zn s.grx).drop s.zn 2 5)).add
      (((((lit 4656).mul s.zn (s.gra.pow 4)).mul s.zn s.grv).mul s.zn (s.grw.pow 4)).drop s.zn 2 5)).add
      ((((((lit 27584).mul s.zn (s.gra.pow 4)).mul s.zn s.grv).mul s.zn (s.grw.pow 3)).mul s.zn s.grx).drop s.zn 2 5)).sub
      ((((((lit 12608).mul s.zn (s.gra.pow 4)).mul s.zn s.grv).mul s.zn (s.grw.pow 2)).mul s.zn (s.grx.pow 2)).drop s.zn 2 5)).sub
      ((((((lit 16448).mul s.zn (s.gra.pow 4)).mul s.zn s.grv).mul s.zn s.grw).mul s.zn (s.grx.pow 3)).drop s.zn 2 5)).add
      (((((lit 8336).mul s.zn (s.gra.pow 4)).mul s.zn s.grv).mul s.zn (s.grx.pow 4)).drop s.zn 2 5)).sub
      (((((lit 2316).mul s.zn (s.gra.pow 2)).mul s.zn s.grd).mul s.zn (s.grv.pow 3)).drop s.zn 2 3)).add
      (((((lit 1548).mul s.zn (s.gra.pow 2)).mul s.zn (s.grp.pow 2)).mul s.zn s.grv).drop s.zn 2 3)).add
      ((((((lit 1596).mul s.zn (s.gra.pow 2)).mul s.zn s.grp).mul s.zn (s.grv.pow 2)).mul s.zn s.grw).drop s.zn 2 3)).sub
      ((((((lit 6784).mul s.zn (s.gra.pow 2)).mul s.zn s.grp).mul s.zn (s.grv.pow 2)).mul s.zn s.grx).drop s.zn 2 3)).add
      (((((lit 636).mul s.zn (s.gra.pow 2)).mul s.zn s.grq).mul s.zn (s.grv.pow 2)).drop s.zn 2 3)).sub
      (((((lit 384).mul s.zn (s.gra.pow 2)).mul s.zn (s.grv.pow 3)).mul s.zn (s.grw.pow 2)).drop s.zn 2 3)).sub
      ((((((lit 3152).mul s.zn (s.gra.pow 2)).mul s.zn (s.grv.pow 3)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 2 3)).add
      (((((lit 6688).mul s.zn (s.gra.pow 2)).mul s.zn (s.grv.pow 3)).mul s.zn (s.grx.pow 2)).drop s.zn 2 3)).add
      (((lit 111).mul s.zn (s.grv.pow 5)).drop s.zn 2 1)))
  simpa only [Nat.cast_ofNat,Nat.cast_one,add_zero,zero_add,sub_zero,zero_sub,neg_zero,mul_zero] using u

end CommonTC
end QSR.Integration.Ord.AxisField.Lower
