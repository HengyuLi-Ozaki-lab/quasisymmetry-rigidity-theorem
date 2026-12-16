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

noncomputable def faceLo4 {F : Type} [Field F] (a c l w p5 p6 k x : F) : F :=
  ((((-((((((48*(a^3))*c)*(k^2))*l)*p6)*(w^2)))+(((((48*(a^3))*c)*(k^2))*l)*(w^2)))+((((((36*(a^3))*c)*(k^2))*l)*w)*x))-(((((72*(a^3))*c)*(k^2))*p5)*(w^2)))

theorem pickLo4 (s : Env O η z Z) :
    Gr O η z 4 2 (gLo4W0m s.a s.c s.l s.w s.p5 s.p6 s.p7 s.p8 s.p9 s.p10 s.p13 s.p15 s.k s.t s.x s.d s.v s.p s.q) (faceLo4 s.a₀ s.c₀ s.l₀ s.w₀ s.p5₀ s.p6₀ s.k₀ s.x₀) := by
  have lit := Gr.lit O η z
  have u := ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((lit 296).mul s.zn (s.gra.pow 4)).mul s.zn s.grp6).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).mul s.zn (s.grw.pow 2)).drop s.zn 2 3).add
      ((((((((lit 3616).mul s.zn (s.gra.pow 4)).mul s.zn s.grp6).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 2 3)).sub
      (((((((lit 2136).mul s.zn (s.gra.pow 4)).mul s.zn s.grp6).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).mul s.zn (s.grx.pow 2)).drop s.zn 2 3)).sub
      (((((lit 336).mul s.zn (s.gra.pow 4)).mul s.zn s.grp6).mul s.zn s.grv).drop s.zn 2 1)).add
      ((((((lit 54).mul s.zn (s.gra.pow 4)).mul s.zn (s.grp7.pow 2)).mul s.zn (s.grt.pow 4)).mul s.zn s.grv).drop s.zn 6 5)).add
      ((((((lit 12).mul s.zn (s.gra.pow 4)).mul s.zn (s.grp7.pow 2)).mul s.zn (s.grt.pow 2)).mul s.zn (s.grw.pow 2)).drop s.zn 3 4)).add
      (((((((lit 84).mul s.zn (s.gra.pow 4)).mul s.zn (s.grp7.pow 2)).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 3 4)).add
      ((((((lit 192).mul s.zn (s.gra.pow 4)).mul s.zn s.grp8).mul s.zn (s.grt.pow 2)).mul s.zn (s.grw.pow 2)).drop s.zn 3 4)).sub
      (((((((lit 384).mul s.zn (s.gra.pow 4)).mul s.zn s.grp8).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 3 4)).add
      (((((lit 384).mul s.zn (s.gra.pow 4)).mul s.zn s.grp9).mul s.zn s.grv).drop s.zn 2 1)).sub
      ((((((lit 1092).mul s.zn (s.gra.pow 4)).mul s.zn s.grq).mul s.zn (s.grt.pow 6)).mul s.zn s.grv).drop s.zn 5 6)).sub
      (((((lit 84).mul s.zn (s.gra.pow 4)).mul s.zn s.grq).mul s.zn (s.grt.pow 2)).drop s.zn 2 3)).add
      (((((lit 3534).mul s.zn (s.gra.pow 4)).mul s.zn (s.grt.pow 8)).mul s.zn (s.grv.pow 3)).drop s.zn 8 7)).sub
      ((((((lit 7890).mul s.zn (s.gra.pow 4)).mul s.zn (s.grt.pow 6)).mul s.zn (s.grv.pow 2)).mul s.zn (s.grw.pow 2)).drop s.zn 5 6)).sub
      (((((((lit 22140).mul s.zn (s.gra.pow 4)).mul s.zn (s.grt.pow 6)).mul s.zn (s.grv.pow 2)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 5 6)).add
      ((((((lit 13208).mul s.zn (s.gra.pow 4)).mul s.zn (s.grt.pow 6)).mul s.zn (s.grv.pow 2)).mul s.zn (s.grx.pow 2)).drop s.zn 5 6)).add
      (((((lit 1224).mul s.zn (s.gra.pow 4)).mul s.zn (s.grt.pow 4)).mul s.zn (s.grv.pow 2)).drop s.zn 5 4)).sub
      ((((((lit 2024).mul s.zn (s.gra.pow 4)).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).mul s.zn (s.grw.pow 2)).drop s.zn 2 3)).sub
      (((((((lit 3408).mul s.zn (s.gra.pow 4)).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 2 3)).add
      ((((((lit 2832).mul s.zn (s.gra.pow 4)).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).mul s.zn (s.grx.pow 2)).drop s.zn 2 3)).add
      ((((lit 240).mul s.zn (s.gra.pow 4)).mul s.zn s.grv).drop s.zn 2 1)).sub
      (((((lit 20).mul s.zn (s.gra.pow 3)).mul s.zn (s.grc.pow 3)).mul s.zn s.grl).drop s.zn 3 2)).add
      ((((((lit 12).mul s.zn (s.gra.pow 3)).mul s.zn (s.grc.pow 2)).mul s.zn s.grd).mul s.zn s.grl).drop s.zn 1 2)).sub
      (((((((lit 30).mul s.zn (s.gra.pow 3)).mul s.zn (s.grc.pow 2)).mul s.zn (s.grk.pow 2)).mul s.zn s.grl).mul s.zn s.grp6).drop s.zn 1 0)).add
      ((((((lit 48).mul s.zn (s.gra.pow 3)).mul s.zn (s.grc.pow 2)).mul s.zn (s.grk.pow 2)).mul s.zn s.grl).drop s.zn 1 0)).add
      ((((((lit 72).mul s.zn (s.gra.pow 3)).mul s.zn (s.grc.pow 2)).mul s.zn (s.grk.pow 2)).mul s.zn s.grp5).drop s.zn 1 0)).sub
      (((((lit 9).mul s.zn (s.gra.pow 3)).mul s.zn (s.grc.pow 2)).mul s.zn (s.grl.pow 3)).drop s.zn 3 2)).sub
      (((((((lit 36).mul s.zn (s.gra.pow 3)).mul s.zn (s.grc.pow 2)).mul s.zn s.grl).mul s.zn s.grp8).mul s.zn (s.grt.pow 2)).drop s.zn 5 4)).sub
      (((((((lit 814).mul s.zn (s.gra.pow 3)).mul s.zn (s.grc.pow 2)).mul s.zn s.grl).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).drop s.zn 4 3)).sub
      ((((((lit 60).mul s.zn (s.gra.pow 3)).mul s.zn (s.grc.pow 2)).mul s.zn s.grl).mul s.zn (s.grw.pow 2)).drop s.zn 1 2)).sub
      (((((((lit 56).mul s.zn (s.gra.pow 3)).mul s.zn (s.grc.pow 2)).mul s.zn s.grl).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 1 2)).add
      ((((((lit 76).mul s.zn (s.gra.pow 3)).mul s.zn (s.grc.pow 2)).mul s.zn s.grl).mul s.zn (s.grx.pow 2)).drop s.zn 1 2)).add
      ((((((lit 336).mul s.zn (s.gra.pow 3)).mul s.zn (s.grc.pow 2)).mul s.zn s.grp7).mul s.zn s.grw).drop s.zn 2 2)).add
      ((((((lit 48).mul s.zn (s.gra.pow 3)).mul s.zn (s.grc.pow 2)).mul s.zn s.grp7).mul s.zn s.grx).drop s.zn 2 2)).add
      ((((((((lit 48).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grd).mul s.zn s.grl).mul s.zn s.grp8).mul s.zn (s.grt.pow 2)).drop s.zn 3 4)).sub
      ((((((((lit 1620).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grd).mul s.zn s.grl).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).drop s.zn 2 3)).add
      (((((((lit 360).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grd).mul s.zn s.grp7).mul s.zn s.grw).drop s.zn 0 2)).sub
      (((((((lit 432).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grd).mul s.zn s.grp7).mul s.zn s.grx).drop s.zn 0 2)).sub
      (((((((lit 48).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn (s.grk.pow 2)).mul s.zn s.grl).mul s.zn s.grp6).mul s.zn (s.grw.pow 2))).add
      ((((((lit 48).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn (s.grk.pow 2)).mul s.zn s.grl).mul s.zn (s.grw.pow 2))).add
      (((((((lit 36).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn (s.grk.pow 2)).mul s.zn s.grl).mul s.zn s.grw).mul s.zn s.grx)).add
      (((((((lit 648).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn (s.grk.pow 2)).mul s.zn s.grp10).mul s.zn s.grw).drop s.zn 0 0)).sub
      (((((((lit 216).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn (s.grk.pow 2)).mul s.zn s.grp13).mul s.zn s.grw).drop s.zn 0 0)).sub
      ((((((lit 72).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn (s.grk.pow 2)).mul s.zn s.grp5).mul s.zn (s.grw.pow 2))).add
      ((((((((lit 450).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn (s.grk.pow 2)).mul s.zn s.grp6).mul s.zn s.grp7).mul s.zn s.grw).drop s.zn 0 0)).add
      (((((((lit 36).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn (s.grk.pow 2)).mul s.zn s.grp7).mul s.zn s.grw).drop s.zn 0 0)).sub
      (((((((lit 108).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn (s.grk.pow 2)).mul s.zn s.grp7).mul s.zn s.grx).drop s.zn 0 0)).add
      (((((((lit 21).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn (s.grl.pow 3)).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).drop s.zn 4 3)).add
      (((((((lit 27).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn (s.grl.pow 2)).mul s.zn s.grp7).mul s.zn s.grw).drop s.zn 2 2)).add
      ((((((((lit 336).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grl).mul s.zn s.grp).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).drop s.zn 2 3)).sub
      ((((((((lit 452).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grl).mul s.zn s.grp).mul s.zn (s.grt.pow 2)).mul s.zn s.grx).drop s.zn 2 3)).sub
      (((((((lit 120).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grl).mul s.zn s.grp6).mul s.zn s.grv).drop s.zn 2 1)).add
      ((((((((lit 48).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grl).mul s.zn s.grp8).mul s.zn (s.grt.pow 4)).mul s.zn s.grv).drop s.zn 6 5)).sub
      ((((((((lit 72).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grl).mul s.zn s.grp8).mul s.zn (s.grt.pow 2)).mul s.zn (s.grw.pow 2)).drop s.zn 3 4)).add
      (((((((((lit 336).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grl).mul s.zn s.grp8).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 3 4)).sub
      ((((((((lit 192).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grl).mul s.zn s.grp8).mul s.zn (s.grt.pow 2)).mul s.zn (s.grx.pow 2)).drop s.zn 3 4)).sub
      (((((((lit 24).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grl).mul s.zn s.grq).mul s.zn (s.grt.pow 2)).drop s.zn 2 3)).add
      (((((((lit 1849).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grl).mul s.zn (s.grt.pow 4)).mul s.zn (s.grv.pow 2)).drop s.zn 5 4)).sub
      ((((((((lit 1352).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grl).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).mul s.zn (s.grw.pow 2)).drop s.zn 2 3)).sub
      (((((((((lit 2080).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grl).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 2 3)).add
      ((((((((lit 2484).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grl).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).mul s.zn (s.grx.pow 2)).drop s.zn 2 3)).add
      ((((((lit 132).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grl).mul s.zn s.grv).drop s.zn 2 1)).sub
      (((((((lit 108).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grp).mul s.zn s.grp7).mul s.zn (s.grt.pow 2)).drop s.zn 3 3)).sub
      (((((((lit 72).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grp15).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).drop s.zn 4 4)).add
      (((((((lit 144).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grp15).mul s.zn (s.grt.pow 2)).mul s.zn s.grx).drop s.zn 4 4)).sub
      ((((((lit 60).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grp5).mul s.zn s.grv).drop s.zn 2 1)).add
      ((((((((lit 270).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grp7).mul s.zn s.grp8).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).drop s.zn 4 4)).sub
      ((((((((lit 288).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grp7).mul s.zn s.grp8).mul s.zn (s.grt.pow 2)).mul s.zn s.grx).drop s.zn 4 4)).sub
      ((((((((lit 1254).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grp7).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).mul s.zn s.grw).drop s.zn 3 3)).add
      ((((((((lit 552).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grp7).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).mul s.zn s.grx).drop s.zn 3 3)).add
      ((((((lit 276).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grp7).mul s.zn (s.grw.pow 3)).drop s.zn 0 2)).add
      (((((((lit 72).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grp7).mul s.zn (s.grw.pow 2)).mul s.zn s.grx).drop s.zn 0 2))
  simpa only [Nat.cast_ofNat,Nat.cast_one,add_zero,zero_add,sub_zero,zero_sub,neg_zero,mul_zero] using u

noncomputable def faceLo5 {F : Type} [Field F] (a c l w p6 p7 p8 p11 p14 k x d : F) : F :=
  ((((((((((((9*(a^2))*(c^2))*(k^2))*(l^2))*(w^2))+(((((72*(a^2))*c)*d)*(k^2))*p8))-(((((720*(a^2))*c)*(k^2))*p11)*(w^2)))+(((((216*(a^2))*c)*(k^2))*p14)*(w^2)))-((((((384*(a^2))*c)*(k^2))*p6)*p8)*(w^2)))-(((((108*(a^2))*c)*(k^2))*(p7^2))*(w^2)))-(((((336*(a^2))*c)*(k^2))*p8)*(w^2)))+((((((288*(a^2))*c)*(k^2))*p8)*w)*x))

theorem pickLo5 (s : Env O η z Z) :
    Gr O η z 4 2 (gLo5W0m s.a s.c s.l s.w s.p5 s.p6 s.p7 s.p8 s.p10 s.p11 s.p13 s.p14 s.k s.t s.x s.d s.v s.p s.q) (faceLo5 s.a₀ s.c₀ s.l₀ s.w₀ s.p6₀ s.p7₀ s.p8₀ s.p11₀ s.p14₀ s.k₀ s.x₀ s.d₀) := by
  have lit := Gr.lit O η z
  have u := ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((lit 348).neg.mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grp7).mul s.zn s.grw).mul s.zn (s.grx.pow 2)).drop s.zn 0 2).add
      (((((((lit 1572).mul s.zn (s.gra.pow 3)).mul s.zn s.grd).mul s.zn s.grl).mul s.zn (s.grt.pow 4)).mul s.zn (s.grv.pow 2)).drop s.zn 3 4)).sub
      ((((((lit 120).mul s.zn (s.gra.pow 3)).mul s.zn s.grd).mul s.zn s.grl).mul s.zn s.grv).drop s.zn 0 1)).sub
      ((((((((lit 756).mul s.zn (s.gra.pow 3)).mul s.zn s.grd).mul s.zn s.grp7).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).mul s.zn s.grw).drop s.zn 1 3)).add
      ((((((((lit 288).mul s.zn (s.gra.pow 3)).mul s.zn s.grd).mul s.zn s.grp7).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).mul s.zn s.grx).drop s.zn 1 3)).add
      (((((((lit 6).mul s.zn (s.gra.pow 3)).mul s.zn (s.grl.pow 3)).mul s.zn s.grp).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).drop s.zn 2 3)).add
      ((((((lit 6).mul s.zn (s.gra.pow 3)).mul s.zn (s.grl.pow 3)).mul s.zn (s.grt.pow 4)).mul s.zn (s.grv.pow 2)).drop s.zn 5 4)).sub
      (((((((lit 42).mul s.zn (s.gra.pow 3)).mul s.zn (s.grl.pow 3)).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).mul s.zn (s.grw.pow 2)).drop s.zn 2 3)).add
      ((((((((lit 36).mul s.zn (s.gra.pow 3)).mul s.zn (s.grl.pow 3)).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 2 3)).add
      ((((((((lit 27).mul s.zn (s.gra.pow 3)).mul s.zn (s.grl.pow 2)).mul s.zn s.grp7).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).mul s.zn s.grw).drop s.zn 3 3)).sub
      ((((((lit 12).mul s.zn (s.gra.pow 3)).mul s.zn s.grl).mul s.zn (s.grp.pow 2)).mul s.zn (s.grt.pow 4)).drop s.zn 3 4)).sub
      ((((((((lit 588).mul s.zn (s.gra.pow 3)).mul s.zn s.grl).mul s.zn s.grp).mul s.zn (s.grt.pow 4)).mul s.zn s.grv).mul s.zn s.grw).drop s.zn 3 4)).add
      ((((((((lit 640).mul s.zn (s.gra.pow 3)).mul s.zn s.grl).mul s.zn s.grp).mul s.zn (s.grt.pow 4)).mul s.zn s.grv).mul s.zn s.grx).drop s.zn 3 4)).sub
      ((((((lit 360).mul s.zn (s.gra.pow 3)).mul s.zn s.grl).mul s.zn s.grp).mul s.zn s.grw).drop s.zn 0 1)).add
      ((((((lit 168).mul s.zn (s.gra.pow 3)).mul s.zn s.grl).mul s.zn s.grp).mul s.zn s.grx).drop s.zn 0 1)).add
      (((((((lit 228).mul s.zn (s.gra.pow 3)).mul s.zn s.grl).mul s.zn s.grp6).mul s.zn (s.grt.pow 2)).mul s.zn (s.grv.pow 2)).drop s.zn 3 2)).add
      (((((((lit 48).mul s.zn (s.gra.pow 3)).mul s.zn s.grl).mul s.zn s.grp6).mul s.zn s.grv).mul s.zn (s.grw.pow 2)).drop s.zn 0 1)).add
      (((((((lit 204).mul s.zn (s.gra.pow 3)).mul s.zn s.grl).mul s.zn s.grq).mul s.zn (s.grt.pow 4)).mul s.zn s.grv).drop s.zn 3 4)).sub
      (((((lit 84).mul s.zn (s.gra.pow 3)).mul s.zn s.grl).mul s.zn s.grq).drop s.zn 0 1)).sub
      ((((((lit 810).mul s.zn (s.gra.pow 3)).mul s.zn s.grl).mul s.zn (s.grt.pow 6)).mul s.zn (s.grv.pow 3)).drop s.zn 6 5)).add
      (((((((lit 926).mul s.zn (s.gra.pow 3)).mul s.zn s.grl).mul s.zn (s.grt.pow 4)).mul s.zn (s.grv.pow 2)).mul s.zn (s.grw.pow 2)).drop s.zn 3 4)).add
      ((((((((lit 4256).mul s.zn (s.gra.pow 3)).mul s.zn s.grl).mul s.zn (s.grt.pow 4)).mul s.zn (s.grv.pow 2)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 3 4)).sub
      (((((((lit 3736).mul s.zn (s.gra.pow 3)).mul s.zn s.grl).mul s.zn (s.grt.pow 4)).mul s.zn (s.grv.pow 2)).mul s.zn (s.grx.pow 2)).drop s.zn 3 4)).sub
      ((((((lit 96).mul s.zn (s.gra.pow 3)).mul s.zn s.grl).mul s.zn (s.grt.pow 2)).mul s.zn (s.grv.pow 2)).drop s.zn 3 2)).sub
      ((((((lit 60).mul s.zn (s.gra.pow 3)).mul s.zn s.grl).mul s.zn s.grv).mul s.zn (s.grw.pow 2)).drop s.zn 0 1)).sub
      (((((((lit 216).mul s.zn (s.gra.pow 3)).mul s.zn s.grl).mul s.zn s.grv).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 0 1)).add
      ((((((lit 108).mul s.zn (s.gra.pow 3)).mul s.zn s.grp).mul s.zn s.grp5).mul s.zn s.grw).drop s.zn 0 1)).sub
      ((((((lit 48).mul s.zn (s.gra.pow 3)).mul s.zn s.grp).mul s.zn s.grp5).mul s.zn s.grx).drop s.zn 0 1)).add
      (((((((lit 18).mul s.zn (s.gra.pow 3)).mul s.zn s.grp).mul s.zn s.grp7).mul s.zn (s.grt.pow 4)).mul s.zn s.grv).drop s.zn 4 4)).add
      (((((((lit 108).mul s.zn (s.gra.pow 3)).mul s.zn s.grp).mul s.zn s.grp7).mul s.zn (s.grt.pow 2)).mul s.zn (s.grw.pow 2)).drop s.zn 1 3)).sub
      ((((((((lit 276).mul s.zn (s.gra.pow 3)).mul s.zn s.grp).mul s.zn s.grp7).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 1 3)).sub
      ((((((lit 432).mul s.zn (s.gra.pow 3)).mul s.zn s.grp10).mul s.zn s.grv).mul s.zn s.grw).drop s.zn 1 1)).add
      ((((((lit 144).mul s.zn (s.gra.pow 3)).mul s.zn s.grp13).mul s.zn s.grv).mul s.zn s.grw).drop s.zn 1 1)).add
      (((((lit 24).mul s.zn (s.gra.pow 3)).mul s.zn s.grp5).mul s.zn s.grq).drop s.zn 0 1)).sub
      ((((((lit 48).mul s.zn (s.gra.pow 3)).mul s.zn s.grp5).mul s.zn (s.grt.pow 2)).mul s.zn (s.grv.pow 2)).drop s.zn 3 2)).add
      ((((((lit 36).mul s.zn (s.gra.pow 3)).mul s.zn s.grp5).mul s.zn s.grv).mul s.zn (s.grw.pow 2)).drop s.zn 0 1)).sub
      (((((((lit 24).mul s.zn (s.gra.pow 3)).mul s.zn s.grp5).mul s.zn s.grv).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 0 1)).sub
      (((((((lit 252).mul s.zn (s.gra.pow 3)).mul s.zn s.grp6).mul s.zn s.grp7).mul s.zn s.grv).mul s.zn s.grw).drop s.zn 1 1)).add
      (((((((lit 72).mul s.zn (s.gra.pow 3)).mul s.zn s.grp7).mul s.zn s.grq).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).drop s.zn 1 3)).add
      (((((((lit 1233).mul s.zn (s.gra.pow 3)).mul s.zn s.grp7).mul s.zn (s.grt.pow 4)).mul s.zn (s.grv.pow 2)).mul s.zn s.grw).drop s.zn 4 4)).sub
      (((((((lit 618).mul s.zn (s.gra.pow 3)).mul s.zn s.grp7).mul s.zn (s.grt.pow 4)).mul s.zn (s.grv.pow 2)).mul s.zn s.grx).drop s.zn 4 4)).sub
      (((((((lit 672).mul s.zn (s.gra.pow 3)).mul s.zn s.grp7).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).mul s.zn (s.grw.pow 3)).drop s.zn 1 3)).sub
      ((((((((lit 216).mul s.zn (s.gra.pow 3)).mul s.zn s.grp7).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).mul s.zn (s.grw.pow 2)).mul s.zn s.grx).drop s.zn 1 3)).add
      ((((((((lit 540).mul s.zn (s.gra.pow 3)).mul s.zn s.grp7).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).mul s.zn s.grw).mul s.zn (s.grx.pow 2)).drop s.zn 1 3)).add
      ((((((lit 72).mul s.zn (s.gra.pow 3)).mul s.zn s.grp7).mul s.zn s.grv).mul s.zn s.grx).drop s.zn 1 1)).add
      ((((((lit 9).mul s.zn (s.gra.pow 2)).mul s.zn (s.grc.pow 3)).mul s.zn (s.grk.pow 2)).mul s.zn (s.grl.pow 2)).drop s.zn 1 0)).add
      (((((lit 440).mul s.zn (s.gra.pow 2)).mul s.zn (s.grc.pow 3)).mul s.zn s.grp8).drop s.zn 3 2)).add
      ((((((lit 528).mul s.zn (s.gra.pow 2)).mul s.zn (s.grc.pow 2)).mul s.zn s.grd).mul s.zn s.grp8).drop s.zn 1 2)).add
      ((((((lit 9).mul s.zn (s.gra.pow 2)).mul s.zn (s.grc.pow 2)).mul s.zn (s.grk.pow 2)).mul s.zn (s.grl.pow 2)).mul s.zn (s.grw.pow 2))).sub
      ((((((((lit 27).mul s.zn (s.gra.pow 2)).mul s.zn (s.grc.pow 2)).mul s.zn (s.grk.pow 2)).mul s.zn s.grl).mul s.zn s.grp7).mul s.zn s.grw).drop s.zn 0 0)).add
      ((((((lit 144).mul s.zn (s.gra.pow 2)).mul s.zn (s.grc.pow 2)).mul s.zn (s.grk.pow 2)).mul s.zn s.grp11).drop s.zn 1 0)).sub
      ((((((lit 72).mul s.zn (s.gra.pow 2)).mul s.zn (s.grc.pow 2)).mul s.zn (s.grk.pow 2)).mul s.zn s.grp14).drop s.zn 1 0)).add
      (((((((lit 228).mul s.zn (s.gra.pow 2)).mul s.zn (s.grc.pow 2)).mul s.zn (s.grk.pow 2)).mul s.zn s.grp6).mul s.zn s.grp8).drop s.zn 1 0)).add
      ((((((lit 54).mul s.zn (s.gra.pow 2)).mul s.zn (s.grc.pow 2)).mul s.zn (s.grk.pow 2)).mul s.zn (s.grp7.pow 2)).drop s.zn 1 0)).sub
      ((((((lit 192).mul s.zn (s.gra.pow 2)).mul s.zn (s.grc.pow 2)).mul s.zn (s.grk.pow 2)).mul s.zn s.grp8).drop s.zn 1 0)).add
      ((((((lit 18).mul s.zn (s.gra.pow 2)).mul s.zn (s.grc.pow 2)).mul s.zn (s.grl.pow 2)).mul s.zn s.grp8).drop s.zn 3 2)).sub
      ((((((lit 18).mul s.zn (s.gra.pow 2)).mul s.zn (s.grc.pow 2)).mul s.zn (s.grl.pow 2)).mul s.zn s.grv).drop s.zn 2 1)).add
      ((((((lit 36).mul s.zn (s.gra.pow 2)).mul s.zn (s.grc.pow 2)).mul s.zn (s.grp8.pow 2)).mul s.zn (s.grt.pow 2)).drop s.zn 5 4)).sub
      (((((((lit 1076).mul s.zn (s.gra.pow 2)).mul s.zn (s.grc.pow 2)).mul s.zn s.grp8).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).drop s.zn 4 3)).add
      ((((((lit 408).mul s.zn (s.gra.pow 2)).mul s.zn (s.grc.pow 2)).mul s.zn s.grp8).mul s.zn (s.grw.pow 2)).drop s.zn 1 2)).add
      (((((((lit 704).mul s.zn (s.gra.pow 2)).mul s.zn (s.grc.pow 2)).mul s.zn s.grp8).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 1 2)).sub
      ((((((lit 808).mul s.zn (s.gra.pow 2)).mul s.zn (s.grc.pow 2)).mul s.zn s.grp8).mul s.zn (s.grx.pow 2)).drop s.zn 1 2)).add
      ((((((lit 196).mul s.zn (s.gra.pow 2)).mul s.zn (s.grc.pow 2)).mul s.zn (s.grt.pow 2)).mul s.zn (s.grv.pow 2)).drop s.zn 3 2)).add
      ((((((lit 72).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn s.grd).mul s.zn (s.grk.pow 2)).mul s.zn s.grp8)).sub
      ((((((((lit 816).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn s.grd).mul s.zn s.grp8).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).drop s.zn 2 3)).add
      (((((((lit 1524).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn s.grd).mul s.zn (s.grt.pow 2)).mul s.zn (s.grv.pow 2)).drop s.zn 1 2)).sub
      ((((((lit 720).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn (s.grk.pow 2)).mul s.zn s.grp11).mul s.zn (s.grw.pow 2))).add
      ((((((lit 216).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn (s.grk.pow 2)).mul s.zn s.grp14).mul s.zn (s.grw.pow 2))).sub
      (((((((lit 384).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn (s.grk.pow 2)).mul s.zn s.grp6).mul s.zn s.grp8).mul s.zn (s.grw.pow 2))).sub
      ((((((lit 108).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn (s.grk.pow 2)).mul s.zn (s.grp7.pow 2)).mul s.zn (s.grw.pow 2))).sub
      ((((((lit 336).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn (s.grk.pow 2)).mul s.zn s.grp8).mul s.zn (s.grw.pow 2))).add
      (((((((lit 288).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn (s.grk.pow 2)).mul s.zn s.grp8).mul s.zn s.grw).mul s.zn s.grx))
  simpa only [Nat.cast_ofNat,Nat.cast_one,add_zero,zero_add,sub_zero,zero_sub,neg_zero,mul_zero] using u

noncomputable def faceLo6 {F : Type} [Field F] (c w p8 k : F) : F :=
  ((((180*(c^2))*(k^2))*(p8^2))*(w^2))

theorem pickLo6 (s : Env O η z Z) :
    Gr O η z 4 2 (gLo6W0m s.a s.c s.l s.w s.p6 s.p7 s.p8 s.p11 s.p14 s.p15 s.k s.t s.x s.d s.v s.p s.q) (faceLo6 s.c₀ s.w₀ s.p8₀ s.k₀) := by
  have lit := Gr.lit O η z
  have u := (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((lit 12).neg.mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn (s.grl.pow 2)).mul s.zn s.grp8).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).drop s.zn 4 3).add
      (((((((lit 36).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn (s.grl.pow 2)).mul s.zn s.grp8).mul s.zn (s.grw.pow 2)).drop s.zn 1 2)).sub
      ((((((((lit 36).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn (s.grl.pow 2)).mul s.zn s.grp8).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 1 2)).sub
      (((((((lit 72).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 2)).mul s.zn (s.grv.pow 2)).drop s.zn 3 2)).sub
      (((((((lit 18).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn (s.grl.pow 2)).mul s.zn s.grv).mul s.zn (s.grw.pow 2)).drop s.zn 0 1)).add
      ((((((((lit 108).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn s.grl).mul s.zn s.grp7).mul s.zn s.grv).mul s.zn s.grw).drop s.zn 1 1)).sub
      ((((((lit 428).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn (s.grp.pow 2)).mul s.zn (s.grt.pow 2)).drop s.zn 1 2)).add
      ((((((((lit 180).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn s.grp).mul s.zn s.grp8).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).drop s.zn 2 3)).add
      ((((((((lit 32).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn s.grp).mul s.zn s.grp8).mul s.zn (s.grt.pow 2)).mul s.zn s.grx).drop s.zn 2 3)).sub
      ((((((((lit 344).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn s.grp).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).mul s.zn s.grw).drop s.zn 1 2)).add
      ((((((((lit 1728).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn s.grp).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).mul s.zn s.grx).drop s.zn 1 2)).sub
      ((((((lit 96).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn s.grp11).mul s.zn s.grv).drop s.zn 2 1)).add
      ((((((lit 48).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn s.grp14).mul s.zn s.grv).drop s.zn 2 1)).sub
      (((((((lit 240).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn s.grp6).mul s.zn s.grp8).mul s.zn s.grv).drop s.zn 2 1)).add
      ((((((lit 84).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn s.grp6).mul s.zn (s.grv.pow 2)).drop s.zn 1 0)).sub
      ((((((lit 60).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn (s.grp7.pow 2)).mul s.zn s.grv).drop s.zn 2 1)).sub
      (((((((lit 72).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn (s.grp8.pow 2)).mul s.zn (s.grt.pow 2)).mul s.zn (s.grw.pow 2)).drop s.zn 3 4)).add
      ((((((((lit 144).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn (s.grp8.pow 2)).mul s.zn (s.grt.pow 2)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 3 4)).sub
      (((((((lit 24).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn s.grp8).mul s.zn s.grq).mul s.zn (s.grt.pow 2)).drop s.zn 2 3)).add
      (((((((lit 660).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn s.grp8).mul s.zn (s.grt.pow 4)).mul s.zn (s.grv.pow 2)).drop s.zn 5 4)).sub
      ((((((((lit 184).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn s.grp8).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).mul s.zn (s.grw.pow 2)).drop s.zn 2 3)).sub
      (((((((((lit 2048).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn s.grp8).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 2 3)).add
      ((((((((lit 1200).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn s.grp8).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).mul s.zn (s.grx.pow 2)).drop s.zn 2 3)).add
      ((((((lit 240).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn s.grp8).mul s.zn s.grv).drop s.zn 2 1)).sub
      (((((((lit 320).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn s.grq).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).drop s.zn 1 2)).sub
      ((((((lit 960).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn (s.grt.pow 4)).mul s.zn (s.grv.pow 3)).drop s.zn 4 3)).add
      (((((((lit 828).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn (s.grt.pow 2)).mul s.zn (s.grv.pow 2)).mul s.zn (s.grw.pow 2)).drop s.zn 1 2)).sub
      ((((((((lit 120).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn (s.grt.pow 2)).mul s.zn (s.grv.pow 2)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 1 2)).sub
      (((((((lit 1792).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn (s.grt.pow 2)).mul s.zn (s.grv.pow 2)).mul s.zn (s.grx.pow 2)).drop s.zn 1 2)).sub
      (((((lit 228).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn (s.grv.pow 2)).drop s.zn 1 0)).sub
      (((((((lit 24).mul s.zn (s.gra.pow 2)).mul s.zn s.grd).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 2)).mul s.zn (s.grv.pow 2)).drop s.zn 1 2)).add
      ((((((lit 12).mul s.zn (s.gra.pow 2)).mul s.zn (s.grl.pow 2)).mul s.zn (s.grp.pow 2)).mul s.zn (s.grt.pow 2)).drop s.zn 1 2)).add
      ((((((((lit 108).mul s.zn (s.gra.pow 2)).mul s.zn (s.grl.pow 2)).mul s.zn s.grp).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).mul s.zn s.grw).drop s.zn 1 2)).sub
      ((((((((lit 168).mul s.zn (s.gra.pow 2)).mul s.zn (s.grl.pow 2)).mul s.zn s.grp).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).mul s.zn s.grx).drop s.zn 1 2)).add
      (((((((lit 12).mul s.zn (s.gra.pow 2)).mul s.zn (s.grl.pow 2)).mul s.zn s.grq).mul s.zn (s.grt.pow 2)).mul s.zn s.grv).drop s.zn 1 2)).add
      ((((((lit 12).mul s.zn (s.gra.pow 2)).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 4)).mul s.zn (s.grv.pow 3)).drop s.zn 4 3)).add
      (((((((lit 84).mul s.zn (s.gra.pow 2)).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 2)).mul s.zn (s.grv.pow 2)).mul s.zn (s.grw.pow 2)).drop s.zn 1 2)).sub
      ((((((((lit 144).mul s.zn (s.gra.pow 2)).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 2)).mul s.zn (s.grv.pow 2)).mul s.zn s.grw).mul s.zn s.grx).drop s.zn 1 2)).add
      (((((((lit 96).mul s.zn (s.gra.pow 2)).mul s.zn (s.grl.pow 2)).mul s.zn (s.grt.pow 2)).mul s.zn (s.grv.pow 2)).mul s.zn (s.grx.pow 2)).drop s.zn 1 2)).sub
      ((((((((lit 126).mul s.zn (s.gra.pow 2)).mul s.zn s.grl).mul s.zn s.grp7).mul s.zn (s.grt.pow 2)).mul s.zn (s.grv.pow 2)).mul s.zn s.grw).drop s.zn 2 2)).add
      ((((((lit 384).mul s.zn (s.gra.pow 2)).mul s.zn s.grp11).mul s.zn s.grv).mul s.zn (s.grw.pow 2)).drop s.zn 0 1)).sub
      ((((((lit 96).mul s.zn (s.gra.pow 2)).mul s.zn s.grp14).mul s.zn s.grv).mul s.zn (s.grw.pow 2)).drop s.zn 0 1)).add
      (((((((lit 96).mul s.zn (s.gra.pow 2)).mul s.zn s.grp6).mul s.zn s.grp8).mul s.zn s.grv).mul s.zn (s.grw.pow 2)).drop s.zn 0 1)).sub
      ((((((lit 438).mul s.zn (s.gra.pow 2)).mul s.zn s.grp6).mul s.zn (s.grt.pow 2)).mul s.zn (s.grv.pow 3)).drop s.zn 2 1)).add
      ((((((lit 12).mul s.zn (s.gra.pow 2)).mul s.zn (s.grp7.pow 2)).mul s.zn s.grv).mul s.zn (s.grw.pow 2)).drop s.zn 0 1)).add
      ((((((lit 192).mul s.zn (s.gra.pow 2)).mul s.zn s.grp8).mul s.zn s.grv).mul s.zn (s.grw.pow 2)).drop s.zn 0 1)).add
      (((((lit 558).mul s.zn (s.gra.pow 2)).mul s.zn (s.grt.pow 6)).mul s.zn (s.grv.pow 4)).drop s.zn 5 4)).add
      (((((lit 540).mul s.zn (s.gra.pow 2)).mul s.zn (s.grt.pow 2)).mul s.zn (s.grv.pow 3)).drop s.zn 2 1)).sub
      (((((((lit 18).mul s.zn s.gra).mul s.zn (s.grc.pow 3)).mul s.zn (s.grk.pow 2)).mul s.zn s.grl).mul s.zn s.grp8).drop s.zn 1 0)).add
      (((((((lit 216).mul s.zn s.gra).mul s.zn (s.grc.pow 2)).mul s.zn (s.grk.pow 2)).mul s.zn s.grp15).mul s.zn s.grw).drop s.zn 0 0)).sub
      ((((((((lit 324).mul s.zn s.gra).mul s.zn (s.grc.pow 2)).mul s.zn (s.grk.pow 2)).mul s.zn s.grp7).mul s.zn s.grp8).mul s.zn s.grw).drop s.zn 0 0)).add
      (((((((lit 120).mul s.zn s.gra).mul s.zn (s.grc.pow 2)).mul s.zn s.grl).mul s.zn s.grp8).mul s.zn s.grv).drop s.zn 2 1)).add
      ((((((lit 57).mul s.zn s.gra).mul s.zn (s.grc.pow 2)).mul s.zn s.grl).mul s.zn (s.grv.pow 2)).drop s.zn 1 0)).sub
      ((((((((lit 120).mul s.zn s.gra).mul s.zn s.grc).mul s.zn s.grl).mul s.zn s.grp8).mul s.zn (s.grt.pow 2)).mul s.zn (s.grv.pow 2)).drop s.zn 3 2)).sub
      ((((((((lit 24).mul s.zn s.gra).mul s.zn s.grc).mul s.zn s.grl).mul s.zn s.grp8).mul s.zn s.grv).mul s.zn (s.grw.pow 2)).drop s.zn 0 1)).add
      (((((((lit 33).mul s.zn s.gra).mul s.zn s.grc).mul s.zn s.grl).mul s.zn (s.grt.pow 2)).mul s.zn (s.grv.pow 3)).drop s.zn 2 1)).sub
      (((((((lit 108).mul s.zn s.gra).mul s.zn s.grc).mul s.zn s.grp).mul s.zn s.grp7).mul s.zn s.grv).drop s.zn 0 0)).sub
      (((((((lit 144).mul s.zn s.gra).mul s.zn s.grc).mul s.zn s.grp15).mul s.zn s.grv).mul s.zn s.grw).drop s.zn 1 1)).add
      ((((((((lit 252).mul s.zn s.gra).mul s.zn s.grc).mul s.zn s.grp7).mul s.zn s.grp8).mul s.zn s.grv).mul s.zn s.grw).drop s.zn 1 1)).sub
      (((((((lit 315).mul s.zn s.gra).mul s.zn s.grc).mul s.zn s.grp7).mul s.zn (s.grv.pow 2)).mul s.zn s.grw).drop s.zn 0 0)).sub
      ((((((lit 126).mul s.zn s.gra).mul s.zn s.grl).mul s.zn (s.grt.pow 4)).mul s.zn (s.grv.pow 4)).drop s.zn 3 2)).add
      (((((((lit 72).mul s.zn s.gra).mul s.zn s.grp).mul s.zn s.grp7).mul s.zn (s.grt.pow 2)).mul s.zn (s.grv.pow 2)).drop s.zn 1 1)).add
      (((((((lit 243).mul s.zn s.gra).mul s.zn s.grp7).mul s.zn (s.grt.pow 2)).mul s.zn (s.grv.pow 3)).mul s.zn s.grw).drop s.zn 1 1)).sub
      (((((lit 72).mul s.zn (s.grc.pow 3)).mul s.zn (s.grk.pow 2)).mul s.zn (s.grp8.pow 2)).drop s.zn 1 0)).add
      (((((lit 180).mul s.zn (s.grc.pow 2)).mul s.zn (s.grk.pow 2)).mul s.zn (s.grp8.pow 2)).mul s.zn (s.grw.pow 2))).add
      (((((lit 72).mul s.zn (s.grc.pow 2)).mul s.zn (s.grp8.pow 2)).mul s.zn s.grv).drop s.zn 2 1)).sub
      (((((lit 210).mul s.zn (s.grc.pow 2)).mul s.zn s.grp8).mul s.zn (s.grv.pow 2)).drop s.zn 1 0)).sub
      ((((((lit 72).mul s.zn s.grc).mul s.zn (s.grp8.pow 2)).mul s.zn s.grv).mul s.zn (s.grw.pow 2)).drop s.zn 0 1)).add
      ((((((lit 228).mul s.zn s.grc).mul s.zn s.grp8).mul s.zn (s.grt.pow 2)).mul s.zn (s.grv.pow 3)).drop s.zn 2 1)).add
      (((((lit 63).mul s.zn s.grc).mul s.zn (s.grt.pow 2)).mul s.zn (s.grv.pow 4)).drop s.zn 1 0))
  simpa only [Nat.cast_ofNat,Nat.cast_one,add_zero,zero_add,sub_zero,zero_sub,neg_zero,mul_zero] using u

end CommonTC
end QSR.Integration.Ord.AxisField.Lower
