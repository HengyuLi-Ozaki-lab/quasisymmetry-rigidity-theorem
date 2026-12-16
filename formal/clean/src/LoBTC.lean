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

theorem pickLo2 (s : Env O η z Z) :
    Gr O η z 4 2 (gLo2W0m s.a s.c s.l s.w s.p5 s.p6 s.p7 s.p8 s.p9 s.p11 s.p12 s.p14 s.p16 s.k s.t s.x s.d s.f s.g s.v s.p s.q) 0 := by
  have lit := Gr.lit O η z
  have u := ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((lit 996).mul s.zn (s.gra.pow 5)).mul s.zn s.grp7).mul s.zn (s.grt.pow 4)).mul s.zn s.grw).mul s.zn (s.grx.pow 2)).drop s.zn 4 6).sub
      ((((((lit 1032).mul s.zn (s.gra.pow 5)).mul s.zn s.grp7).mul s.zn (s.grt.pow 4)).mul s.zn (s.grx.pow 3)).drop s.zn 4 6)).add
      ((((((lit 288).mul s.zn (s.gra.pow 5)).mul s.zn s.grp7).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).drop s.zn 4 4)).sub
      ((((((lit 108).mul s.zn (s.gra.pow 5)).mul s.zn s.grp7).mul s.zn (s.grt.pow 2)).mul s.zn s.grx).drop s.zn 4 4)).sub
      (((((lit 1328).mul s.zn (s.gra.pow 4)).mul s.zn (s.grc.pow 3)).mul s.zn (s.grt.pow 2)).drop s.zn 5 4)).sub
      ((((((lit 4000).mul s.zn (s.gra.pow 4)).mul s.zn (s.grc.pow 2)).mul s.zn s.grd).mul s.zn (s.grt.pow 2)).drop s.zn 3 4)).add
      ((((((lit 191).mul s.zn (s.gra.pow 4)).mul s.zn (s.grc.pow 2)).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 2)).drop s.zn 5 4)).sub
      (((((lit 592).mul s.zn (s.gra.pow 4)).mul s.zn (s.grc.pow 2)).mul s.zn s.grp6).drop s.zn 3 2)).sub
      ((((((lit 26).mul s.zn (s.gra.pow 4)).mul s.zn (s.grc.pow 2)).mul s.zn s.grp8).mul s.zn (s.grt.pow 4)).drop s.zn 7 6)).add
      ((((((lit 6424).mul s.zn (s.gra.pow 4)).mul s.zn (s.grc.pow 2)).mul s.zn (s.grt.pow 4)).mul s.zn s.grv).drop s.zn 6 5)).sub
      ((((((lit 6240).mul s.zn (s.gra.pow 4)).mul s.zn (s.grc.pow 2)).mul s.zn (s.grt.pow 2)).mul s.zn (s.grw.pow 2)).drop s.zn 3 4)).sub
      (((((((lit 96).mul s.zn (s.gra.pow 4)).mul s.zn (s.grc.pow 2)).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 3 4)).add
      ((((((lit 784).mul s.zn (s.gra.pow 4)).mul s.zn (s.grc.pow 2)).mul s.zn (s.grt.pow 2)).mul s.zn (s.grx.pow 2)).drop s.zn 3 4)).add
      ((((lit 776).mul s.zn (s.gra.pow 4)).mul s.zn (s.grc.pow 2)).drop s.zn 3 2)).sub
      ((((((lit 3632).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn (s.grd.pow 2)).mul s.zn (s.grt.pow 2)).drop s.zn 1 4)).add
      (((((((lit 180).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn s.grd).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 2)).drop s.zn 3 4)).sub
      ((((((lit 936).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn s.grd).mul s.zn s.grp6).drop s.zn 1 2)).sub
      (((((((lit 120).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn s.grd).mul s.zn s.grp8).mul s.zn (s.grt.pow 4)).drop s.zn 5 6)).add
      (((((((lit 12536).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn s.grd).mul s.zn (s.grt.pow 4)).mul s.zn s.grv).drop s.zn 4 5)).sub
      (((((((lit 9712).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn s.grd).mul s.zn (s.grt.pow 2)).mul s.zn (s.grw.pow 2)).drop s.zn 1 4)).add
      ((((((((lit 1312).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn s.grd).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 1 4)).sub
      (((((((lit 1968).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn s.grd).mul s.zn (s.grt.pow 2)).mul s.zn (s.grx.pow 2)).drop s.zn 1 4)).add
      (((((lit 1288).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn s.grd).drop s.zn 1 2)).add
      (((((((lit 1280).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn s.grf).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).drop s.zn 1 4)).sub
      (((((((lit 512).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn s.grf).mul s.zn (s.grt.pow 2)).mul s.zn s.grx).drop s.zn 1 4)).add
      ((((((lit 192).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn s.grg).mul s.zn (s.grt.pow 2)).drop s.zn 1 4)).add
      ((((((lit 72).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn (s.grk.pow 2)).mul s.zn s.grp12).drop s.zn 1 0)).sub
      ((((((lit 96).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn (s.grk.pow 2)).mul s.zn (s.grp6.pow 2)).drop s.zn 1 0)).add
      ((((((lit 72).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn (s.grk.pow 2)).mul s.zn s.grp6).drop s.zn 1 0)).sub
      ((((((lit 288).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn (s.grk.pow 2)).mul s.zn s.grp9).drop s.zn 1 0)).sub
      (((((lit 120).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn (s.grk.pow 2)).drop s.zn 1 0)).add
      ((((((lit 3).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn (s.grl.pow 4)).mul s.zn (s.grt.pow 2)).drop s.zn 5 4)).add
      ((((((lit 12).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn (s.grl.pow 2)).mul s.zn s.grp6).drop s.zn 3 2)).sub
      (((((((lit 12).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn (s.grl.pow 2)).mul s.zn s.grp8).mul s.zn (s.grt.pow 4)).drop s.zn 7 6)).sub
      (((((((lit 244).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 4)).mul s.zn s.grv).drop s.zn 6 5)).sub
      (((((((lit 294).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 2)).mul s.zn (s.grw.pow 2)).drop s.zn 3 4)).add
      ((((((((lit 1308).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 3 4)).sub
      (((((((lit 680).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 2)).mul s.zn (s.grx.pow 2)).drop s.zn 3 4)).sub
      (((((lit 54).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn (s.grl.pow 2)).drop s.zn 3 2)).sub
      ((((((lit 18).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn s.grl).mul s.zn s.grp5).drop s.zn 3 2)).add
      ((((((((lit 27).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn s.grl).mul s.zn s.grp7).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).drop s.zn 4 4)).sub
      (((((((lit 2392).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn s.grp).mul s.zn (s.grt.pow 4)).mul s.zn s.grw).drop s.zn 4 5)).add
      (((((((lit 448).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn s.grp).mul s.zn (s.grt.pow 4)).mul s.zn s.grx).drop s.zn 4 5)).sub
      ((((((lit 144).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn s.grp11).mul s.zn (s.grt.pow 2)).drop s.zn 5 4)).add
      ((((((lit 24).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn s.grp14).mul s.zn (s.grt.pow 2)).drop s.zn 5 4)).add
      (((((lit 24).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn s.grp16).drop s.zn 3 2)).sub
      (((((((lit 72).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn s.grp6).mul s.zn s.grp8).mul s.zn (s.grt.pow 2)).drop s.zn 5 4)).add
      (((((((lit 1960).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn s.grp6).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).drop s.zn 4 3)).sub
      ((((((lit 624).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn s.grp6).mul s.zn (s.grw.pow 2)).drop s.zn 1 2)).sub
      (((((((lit 976).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn s.grp6).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 1 2)).add
      ((((((lit 992).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn s.grp6).mul s.zn (s.grx.pow 2)).drop s.zn 1 2)).sub
      ((((((lit 30).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn (s.grp7.pow 2)).mul s.zn (s.grt.pow 2)).drop s.zn 5 4)).sub
      (((((((lit 36).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn s.grp8).mul s.zn (s.grt.pow 6)).mul s.zn s.grv).drop s.zn 8 7)).sub
      (((((((lit 4).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn s.grp8).mul s.zn (s.grt.pow 4)).mul s.zn (s.grw.pow 2)).drop s.zn 5 6)).sub
      ((((((((lit 532).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn s.grp8).mul s.zn (s.grt.pow 4)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 5 6)).add
      (((((((lit 608).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn s.grp8).mul s.zn (s.grt.pow 4)).mul s.zn (s.grx.pow 2)).drop s.zn 5 6)).sub
      ((((((lit 48).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn s.grp8).mul s.zn (s.grt.pow 2)).drop s.zn 5 4)).add
      ((((((lit 512).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn s.grq).mul s.zn (s.grt.pow 4)).drop s.zn 4 5)).sub
      ((((((lit 8694).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn (s.grt.pow 6)).mul s.zn (s.grv.pow 2)).drop s.zn 7 6)).add
      (((((((lit 14648).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn (s.grt.pow 4)).mul s.zn s.grv).mul s.zn (s.grw.pow 2)).drop s.zn 4 5)).add
      ((((((((lit 20416).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn (s.grt.pow 4)).mul s.zn s.grv).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 4 5)).sub
      (((((((lit 18288).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn (s.grt.pow 4)).mul s.zn s.grv).mul s.zn (s.grx.pow 2)).drop s.zn 4 5)).sub
      ((((((lit 2248).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).drop s.zn 4 3)).sub
      ((((((lit 4528).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn (s.grt.pow 2)).mul s.zn (s.grw.pow 4)).drop s.zn 1 4)).sub
      (((((((lit 14880).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn (s.grt.pow 2)).mul s.zn (s.grw.pow 3)).mul s.zn s.grx).drop s.zn 1 4)).add
      (((((((lit 21584).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn (s.grt.pow 2)).mul s.zn (s.grw.pow 2)).mul s.zn (s.grx.pow 2)).drop s.zn 1 4)).sub
      (((((((lit 14176).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).mul s.zn (s.grx.pow 3)).drop s.zn 1 4)).add
      ((((((lit 4880).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn (s.grt.pow 2)).mul s.zn (s.grx.pow 4)).drop s.zn 1 4)).add
      (((((lit 2520).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn (s.grw.pow 2)).drop s.zn 1 2)).sub
      ((((((lit 64).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 1 2)).sub
      (((((lit 1648).mul s.zn (s.gra.pow 4)).mul s.zn s.grc).mul s.zn (s.grx.pow 2)).drop s.zn 1 2)).add
      ((((((lit 48).mul s.zn (s.gra.pow 4)).mul s.zn (s.grd.pow 2)).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 2)).drop s.zn 1 4))
  simpa only [Nat.cast_ofNat,Nat.cast_one,add_zero,zero_add,sub_zero,zero_sub,neg_zero,mul_zero] using u

noncomputable def faceLo3 {F : Type} [Field F] (a w p6 p9 p12 k x d : F) : F :=
  ((((((((((((((-120)*(a^4))*d)*(k^2))*p6)+(((288*(a^4))*d)*(k^2)))-((((216*(a^4))*(k^2))*p12)*(w^2)))+((((264*(a^4))*(k^2))*(p6^2))*(w^2)))+((((216*(a^4))*(k^2))*p6)*(w^2)))-(((((504*(a^4))*(k^2))*p6)*w)*x))+((((576*(a^4))*(k^2))*p9)*(w^2)))-(((408*(a^4))*(k^2))*(w^2)))+((((672*(a^4))*(k^2))*w)*x))+(((144*(a^4))*(k^2))*(x^2)))

theorem pickLo3 (s : Env O η z Z) :
    Gr O η z 4 2 (gLo3W0m s.a s.l s.w s.p5 s.p6 s.p7 s.p8 s.p9 s.p11 s.p12 s.p14 s.p16 s.k s.t s.x s.d s.f s.v s.p s.q) (faceLo3 s.a₀ s.w₀ s.p6₀ s.p9₀ s.p12₀ s.k₀ s.x₀ s.d₀) := by
  have lit := Gr.lit O η z
  have u := ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((lit 120).neg.mul s.zn (s.gra.pow 4)).mul s.zn s.grd).mul s.zn (s.grk.pow 2)).mul s.zn s.grp6).add
      ((((lit 288).mul s.zn (s.gra.pow 4)).mul s.zn s.grd).mul s.zn (s.grk.pow 2))).sub
      (((((((lit 60).mul s.zn (s.gra.pow 4)).mul s.zn s.grd).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 4)).mul s.zn s.grv).drop s.zn 4 5)).sub
      (((((((lit 624).mul s.zn (s.gra.pow 4)).mul s.zn s.grd).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 2)).mul s.zn (s.grw.pow 2)).drop s.zn 1 4)).add
      ((((((((lit 1544).mul s.zn (s.gra.pow 4)).mul s.zn s.grd).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 1 4)).sub
      (((((((lit 768).mul s.zn (s.gra.pow 4)).mul s.zn s.grd).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 2)).mul s.zn (s.grx.pow 2)).drop s.zn 1 4)).sub
      (((((lit 12).mul s.zn (s.gra.pow 4)).mul s.zn s.grd).mul s.zn (s.grl.pow 2)).drop s.zn 1 2)).add
      ((((((((lit 72).mul s.zn (s.gra.pow 4)).mul s.zn s.grd).mul s.zn s.grl).mul s.zn s.grp7).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).drop s.zn 2 4)).add
      (((((((lit 1464).mul s.zn (s.gra.pow 4)).mul s.zn s.grd).mul s.zn s.grp6).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).drop s.zn 2 3)).sub
      ((((((lit 7284).mul s.zn (s.gra.pow 4)).mul s.zn s.grd).mul s.zn (s.grt.pow 6)).mul s.zn (s.grv.pow 2)).drop s.zn 5 6)).sub
      ((((((lit 1776).mul s.zn (s.gra.pow 4)).mul s.zn s.grd).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).drop s.zn 2 3)).sub
      (((((((lit 72).mul s.zn (s.gra.pow 4)).mul s.zn s.grf).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).drop s.zn 1 4)).add
      (((((((lit 48).mul s.zn (s.gra.pow 4)).mul s.zn s.grf).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 2)).mul s.zn s.grx).drop s.zn 1 4)).sub
      (((((lit 216).mul s.zn (s.gra.pow 4)).mul s.zn (s.grk.pow 2)).mul s.zn s.grp12).mul s.zn (s.grw.pow 2))).add
      (((((lit 264).mul s.zn (s.gra.pow 4)).mul s.zn (s.grk.pow 2)).mul s.zn (s.grp6.pow 2)).mul s.zn (s.grw.pow 2))).add
      (((((lit 216).mul s.zn (s.gra.pow 4)).mul s.zn (s.grk.pow 2)).mul s.zn s.grp6).mul s.zn (s.grw.pow 2))).sub
      ((((((lit 504).mul s.zn (s.gra.pow 4)).mul s.zn (s.grk.pow 2)).mul s.zn s.grp6).mul s.zn s.grw).mul s.zn s.grx)).add
      (((((lit 576).mul s.zn (s.gra.pow 4)).mul s.zn (s.grk.pow 2)).mul s.zn s.grp9).mul s.zn (s.grw.pow 2))).sub
      ((((lit 408).mul s.zn (s.gra.pow 4)).mul s.zn (s.grk.pow 2)).mul s.zn (s.grw.pow 2))).add
      (((((lit 672).mul s.zn (s.gra.pow 4)).mul s.zn (s.grk.pow 2)).mul s.zn s.grw).mul s.zn s.grx)).add
      ((((lit 144).mul s.zn (s.gra.pow 4)).mul s.zn (s.grk.pow 2)).mul s.zn (s.grx.pow 2))).sub
      ((((((lit 3).mul s.zn (s.gra.pow 4)).mul s.zn (s.grl.pow 4)).mul s.zn (s.grt.pow 4)).mul s.zn s.grv).drop s.zn 6 5)).add
      ((((((lit 9).mul s.zn (s.gra.pow 4)).mul s.zn (s.grl.pow 4)).mul s.zn (s.grt.pow 2)).mul s.zn (s.grw.pow 2)).drop s.zn 3 4)).sub
      (((((((lit 6).mul s.zn (s.gra.pow 4)).mul s.zn (s.grl.pow 4)).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 3 4)).sub
      (((((((lit 192).mul s.zn (s.gra.pow 4)).mul s.zn (s.grl.pow 2)).mul s.zn s.grp).mul s.zn (s.grt.pow 4)).mul s.zn s.grw).drop s.zn 4 5)).add
      (((((((lit 328).mul s.zn (s.gra.pow 4)).mul s.zn (s.grl.pow 2)).mul s.zn s.grp).mul s.zn (s.grt.pow 4)).mul s.zn s.grx).drop s.zn 4 5)).add
      (((((((lit 18).mul s.zn (s.gra.pow 4)).mul s.zn (s.grl.pow 2)).mul s.zn s.grp6).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).drop s.zn 4 3)).sub
      ((((((lit 60).mul s.zn (s.gra.pow 4)).mul s.zn (s.grl.pow 2)).mul s.zn s.grp6).mul s.zn (s.grw.pow 2)).drop s.zn 1 2)).add
      (((((((lit 60).mul s.zn (s.gra.pow 4)).mul s.zn (s.grl.pow 2)).mul s.zn s.grp6).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 1 2)).sub
      ((((((lit 24).mul s.zn (s.gra.pow 4)).mul s.zn (s.grl.pow 2)).mul s.zn s.grq).mul s.zn (s.grt.pow 4)).drop s.zn 4 5)).add
      ((((((lit 24).mul s.zn (s.gra.pow 4)).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 6)).mul s.zn (s.grv.pow 2)).drop s.zn 7 6)).add
      (((((((lit 604).mul s.zn (s.gra.pow 4)).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 4)).mul s.zn s.grv).mul s.zn (s.grw.pow 2)).drop s.zn 4 5)).sub
      ((((((((lit 1440).mul s.zn (s.gra.pow 4)).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 4)).mul s.zn s.grv).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 4 5)).add
      (((((((lit 312).mul s.zn (s.gra.pow 4)).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 4)).mul s.zn s.grv).mul s.zn (s.grx.pow 2)).drop s.zn 4 5)).sub
      ((((((lit 60).mul s.zn (s.gra.pow 4)).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).drop s.zn 4 3)).sub
      ((((((lit 392).mul s.zn (s.gra.pow 4)).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 2)).mul s.zn (s.grw.pow 4)).drop s.zn 1 4)).add
      (((((((lit 784).mul s.zn (s.gra.pow 4)).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 2)).mul s.zn (s.grw.pow 3)).mul s.zn s.grx).drop s.zn 1 4)).add
      (((((((lit 576).mul s.zn (s.gra.pow 4)).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 2)).mul s.zn (s.grw.pow 2)).mul s.zn (s.grx.pow 2)).drop s.zn 1 4)).sub
      (((((((lit 1200).mul s.zn (s.gra.pow 4)).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).mul s.zn (s.grx.pow 3)).drop s.zn 1 4)).add
      ((((((lit 384).mul s.zn (s.gra.pow 4)).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 2)).mul s.zn (s.grx.pow 4)).drop s.zn 1 4)).add
      (((((lit 48).mul s.zn (s.gra.pow 4)).mul s.zn (s.grl.pow 2)).mul s.zn (s.grw.pow 2)).drop s.zn 1 2)).sub
      ((((((lit 24).mul s.zn (s.gra.pow 4)).mul s.zn (s.grl.pow 2)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 1 2)).sub
      (((((lit 48).mul s.zn (s.gra.pow 4)).mul s.zn (s.grl.pow 2)).mul s.zn (s.grx.pow 2)).drop s.zn 1 2)).add
      (((((((lit 36).mul s.zn (s.gra.pow 4)).mul s.zn s.grl).mul s.zn s.grp).mul s.zn s.grp7).mul s.zn (s.grt.pow 4)).drop s.zn 5 5)).add
      ((((((lit 36).mul s.zn (s.gra.pow 4)).mul s.zn s.grl).mul s.zn s.grp5).mul s.zn (s.grw.pow 2)).drop s.zn 1 2)).sub
      (((((((lit 36).mul s.zn (s.gra.pow 4)).mul s.zn s.grl).mul s.zn s.grp5).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 1 2)).sub
      ((((((((lit 252).mul s.zn (s.gra.pow 4)).mul s.zn s.grl).mul s.zn s.grp7).mul s.zn (s.grt.pow 4)).mul s.zn s.grv).mul s.zn s.grw).drop s.zn 5 5)).add
      ((((((((lit 216).mul s.zn (s.gra.pow 4)).mul s.zn s.grl).mul s.zn s.grp7).mul s.zn (s.grt.pow 4)).mul s.zn s.grv).mul s.zn s.grx).drop s.zn 5 5)).add
      (((((((lit 72).mul s.zn (s.gra.pow 4)).mul s.zn s.grl).mul s.zn s.grp7).mul s.zn (s.grt.pow 2)).mul s.zn (s.grw.pow 3)).drop s.zn 2 4)).add
      ((((((((lit 72).mul s.zn (s.gra.pow 4)).mul s.zn s.grl).mul s.zn s.grp7).mul s.zn (s.grt.pow 2)).mul s.zn (s.grw.pow 2)).mul s.zn s.grx).drop s.zn 2 4)).sub
      ((((((((lit 72).mul s.zn (s.gra.pow 4)).mul s.zn s.grl).mul s.zn s.grp7).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).mul s.zn (s.grx.pow 2)).drop s.zn 2 4)).sub
      ((((((lit 162).mul s.zn (s.gra.pow 4)).mul s.zn s.grl).mul s.zn s.grp7).mul s.zn s.grw).drop s.zn 2 2)).sub
      (((((lit 300).mul s.zn (s.gra.pow 4)).mul s.zn (s.grp.pow 2)).mul s.zn (s.grt.pow 6)).drop s.zn 5 6)).sub
      (((((((lit 348).mul s.zn (s.gra.pow 4)).mul s.zn s.grp).mul s.zn s.grp6).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).drop s.zn 2 3)).add
      (((((((lit 8).mul s.zn (s.gra.pow 4)).mul s.zn s.grp).mul s.zn s.grp6).mul s.zn (s.grt.pow 2)).mul s.zn s.grx).drop s.zn 2 3)).add
      (((((((lit 2256).mul s.zn (s.gra.pow 4)).mul s.zn s.grp).mul s.zn (s.grt.pow 6)).mul s.zn s.grv).mul s.zn s.grw).drop s.zn 5 6)).add
      (((((((lit 4312).mul s.zn (s.gra.pow 4)).mul s.zn s.grp).mul s.zn (s.grt.pow 6)).mul s.zn s.grv).mul s.zn s.grx).drop s.zn 5 6)).add
      ((((((lit 828).mul s.zn (s.gra.pow 4)).mul s.zn s.grp).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).drop s.zn 2 3)).sub
      ((((((lit 104).mul s.zn (s.gra.pow 4)).mul s.zn s.grp).mul s.zn (s.grt.pow 2)).mul s.zn s.grx).drop s.zn 2 3)).add
      ((((((lit 384).mul s.zn (s.gra.pow 4)).mul s.zn s.grp11).mul s.zn (s.grt.pow 2)).mul s.zn (s.grw.pow 2)).drop s.zn 3 4)).sub
      (((((((lit 768).mul s.zn (s.gra.pow 4)).mul s.zn s.grp11).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 3 4)).sub
      (((((lit 144).mul s.zn (s.gra.pow 4)).mul s.zn s.grp12).mul s.zn s.grv).drop s.zn 2 1)).sub
      ((((((lit 96).mul s.zn (s.gra.pow 4)).mul s.zn s.grp14).mul s.zn (s.grt.pow 2)).mul s.zn (s.grw.pow 2)).drop s.zn 3 4)).add
      (((((((lit 192).mul s.zn (s.gra.pow 4)).mul s.zn s.grp14).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 3 4)).sub
      (((((lit 24).mul s.zn (s.gra.pow 4)).mul s.zn s.grp16).mul s.zn (s.grw.pow 2)).drop s.zn 1 2)).add
      ((((((lit 24).mul s.zn (s.gra.pow 4)).mul s.zn s.grp16).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 1 2)).add
      ((((((lit 54).mul s.zn (s.gra.pow 4)).mul s.zn s.grp5).mul s.zn s.grp7).mul s.zn s.grw).drop s.zn 2 2)).add
      (((((lit 240).mul s.zn (s.gra.pow 4)).mul s.zn (s.grp6.pow 2)).mul s.zn s.grv).drop s.zn 2 1)).add
      (((((((lit 96).mul s.zn (s.gra.pow 4)).mul s.zn s.grp6).mul s.zn s.grp8).mul s.zn (s.grt.pow 2)).mul s.zn (s.grw.pow 2)).drop s.zn 3 4)).sub
      ((((((((lit 192).mul s.zn (s.gra.pow 4)).mul s.zn s.grp6).mul s.zn s.grp8).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 3 4)).add
      ((((((lit 24).mul s.zn (s.gra.pow 4)).mul s.zn s.grp6).mul s.zn s.grq).mul s.zn (s.grt.pow 2)).drop s.zn 2 3)).sub
      ((((((lit 1230).mul s.zn (s.gra.pow 4)).mul s.zn s.grp6).mul s.zn (s.grt.pow 4)).mul s.zn (s.grv.pow 2)).drop s.zn 5 4))
  simpa only [Nat.cast_ofNat,Nat.cast_one,add_zero,zero_add,sub_zero,zero_sub,neg_zero,mul_zero] using u

end CommonTC
end QSR.Integration.Ord.AxisField.Lower
