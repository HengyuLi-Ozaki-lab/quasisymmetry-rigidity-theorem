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

noncomputable def faceDeep {F : Type} [Field F] (a w t x d f g v p q r Z : F) : F :=
  (t^2*(((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((-960)*(a^4))*(d^3))*Z^4)-((((3664*(a^4))*(d^2))*(w^2))*Z^4))+(((((1088*(a^4))*(d^2))*w)*x)*Z^4))-((((1088*(a^4))*(d^2))*(x^2))*Z^4))+(((((1152*(a^4))*d)*f)*w)*Z^4))+(((((384*(a^4))*d)*f)*x)*Z^4))+((((192*(a^4))*d)*g)*Z^4))-((((1504*(a^4))*d)*(w^4))*Z^4))-(((((16896*(a^4))*d)*(w^3))*x)*Z^4))+(((((27360*(a^4))*d)*(w^2))*(x^2))*Z^4))-(((((20704*(a^4))*d)*w)*(x^3))*Z^4))+((((5376*(a^4))*d)*(x^4))*Z^4))+(((192*(a^4))*(f^2))*Z^4))+((((1888*(a^4))*f)*(w^3))*Z^4))-(((((4064*(a^4))*f)*(w^2))*x)*Z^4))+(((((5312*(a^4))*f)*w)*(x^2))*Z^4))-((((2368*(a^4))*f)*(x^3))*Z^4))+((((480*(a^4))*g)*(w^2))*Z^4))-(((((1184*(a^4))*g)*w)*x)*Z^4))+((((896*(a^4))*g)*(x^2))*Z^4))-((((11776*(a^4))*(w^5))*x)*Z^4))+((((10720*(a^4))*(w^4))*(x^2))*Z^4))+((((3392*(a^4))*(w^3))*(x^3))*Z^4))-((((11664*(a^4))*(w^2))*(x^4))*Z^4))+((((7968*(a^4))*w)*(x^5))*Z^4))-(((1536*(a^4))*(x^6))*Z^4))+((((912*(a^2))*(d^2))*(v^2))*Z^2))-((((240*(a^2))*d)*(p^2))*Z^2))-((((((1128*(a^2))*d)*p)*v)*w)*Z^2))+((((((1376*(a^2))*d)*p)*v)*x)*Z^2))-(((((96*(a^2))*d)*q)*v)*Z^2))+(((((120*(a^2))*d)*(v^2))*(w^2))*Z^2))+((((((3352*(a^2))*d)*(v^2))*w)*x)*Z^2))-(((((2016*(a^2))*d)*(v^2))*(x^2))*Z^2))-(((((528*(a^2))*f)*p)*v)*Z^2))-(((((1152*(a^2))*f)*(v^2))*w)*Z^2))+(((((1488*(a^2))*f)*(v^2))*x)*Z^2))-((((192*(a^2))*g)*(v^2))*Z^2))-((((604*(a^2))*(p^2))*(w^2))*Z^2))+(((((856*(a^2))*(p^2))*w)*x)*Z^2))-((((688*(a^2))*(p^2))*(x^2))*Z^2))-(((((336*(a^2))*p)*q)*w)*Z^2))+(((((720*(a^2))*p)*q)*x)*Z^2))+((((48*(a^2))*p)*r)*Z^2))-(((((304*(a^2))*p)*v)*(w^3))*Z^2))+((((((2112*(a^2))*p)*v)*(w^2))*x)*Z^2))-((((((944*(a^2))*p)*v)*w)*(x^2))*Z^2))+(((((480*(a^2))*p)*v)*(x^3))*Z^2))+(((48*(a^2))*(q^2))*Z^2))-(((((520*(a^2))*q)*v)*(w^2))*Z^2))+((((((1168*(a^2))*q)*v)*w)*x)*Z^2))-(((((976*(a^2))*q)*v)*(x^2))*Z^2))-(((((264*(a^2))*r)*v)*w)*Z^2))+(((((416*(a^2))*r)*v)*x)*Z^2))+((((8*(a^2))*(v^2))*(w^4))*Z^2))+(((((1520*(a^2))*(v^2))*(w^3))*x)*Z^2))-(((((3288*(a^2))*(v^2))*(w^2))*(x^2))*Z^2))+(((((480*(a^2))*(v^2))*w)*(x^3))*Z^2))-((24*d)*(v^4)))+((468*(p^2))*(v^2)))+(((600*p)*(v^3))*w))-(((696*p)*(v^3))*x))+((276*q)*(v^3)))-((69*(v^4))*(w^2)))+(((6*(v^4))*w)*x))+((96*(v^4))*(x^2))))

theorem pickDeep (s : Env O η z Z) :
    Gr O η z 4 2 (s.t^2*gDeepW0m s.a s.w s.x s.d s.f s.g s.v s.p s.q s.r) (faceDeep s.a₀ s.w₀ s.t₀ s.x₀ s.d₀ s.f₀ s.g₀ s.v₀ s.p₀ s.q₀ s.r₀ Z) := by
  have lit := Gr.lit O η z
  have u := ((s.grt.pow 2).mul s.zn (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((lit 960).neg.mul s.zn (s.gra.pow 4)).mul s.zn (s.grd.pow 3)).keep s.zn 4).sub
      (((((lit 3664).mul s.zn (s.gra.pow 4)).mul s.zn (s.grd.pow 2)).mul s.zn (s.grw.pow 2)).keep s.zn 4)).add
      ((((((lit 1088).mul s.zn (s.gra.pow 4)).mul s.zn (s.grd.pow 2)).mul s.zn s.grw).mul s.zn s.grx).keep s.zn 4)).sub
      (((((lit 1088).mul s.zn (s.gra.pow 4)).mul s.zn (s.grd.pow 2)).mul s.zn (s.grx.pow 2)).keep s.zn 4)).add
      ((((((lit 1152).mul s.zn (s.gra.pow 4)).mul s.zn s.grd).mul s.zn s.grf).mul s.zn s.grw).keep s.zn 4)).add
      ((((((lit 384).mul s.zn (s.gra.pow 4)).mul s.zn s.grd).mul s.zn s.grf).mul s.zn s.grx).keep s.zn 4)).add
      (((((lit 192).mul s.zn (s.gra.pow 4)).mul s.zn s.grd).mul s.zn s.grg).keep s.zn 4)).sub
      (((((lit 1504).mul s.zn (s.gra.pow 4)).mul s.zn s.grd).mul s.zn (s.grw.pow 4)).keep s.zn 4)).sub
      ((((((lit 16896).mul s.zn (s.gra.pow 4)).mul s.zn s.grd).mul s.zn (s.grw.pow 3)).mul s.zn s.grx).keep s.zn 4)).add
      ((((((lit 27360).mul s.zn (s.gra.pow 4)).mul s.zn s.grd).mul s.zn (s.grw.pow 2)).mul s.zn (s.grx.pow 2)).keep s.zn 4)).sub
      ((((((lit 20704).mul s.zn (s.gra.pow 4)).mul s.zn s.grd).mul s.zn s.grw).mul s.zn (s.grx.pow 3)).keep s.zn 4)).add
      (((((lit 5376).mul s.zn (s.gra.pow 4)).mul s.zn s.grd).mul s.zn (s.grx.pow 4)).keep s.zn 4)).add
      ((((lit 192).mul s.zn (s.gra.pow 4)).mul s.zn (s.grf.pow 2)).keep s.zn 4)).add
      (((((lit 1888).mul s.zn (s.gra.pow 4)).mul s.zn s.grf).mul s.zn (s.grw.pow 3)).keep s.zn 4)).sub
      ((((((lit 4064).mul s.zn (s.gra.pow 4)).mul s.zn s.grf).mul s.zn (s.grw.pow 2)).mul s.zn s.grx).keep s.zn 4)).add
      ((((((lit 5312).mul s.zn (s.gra.pow 4)).mul s.zn s.grf).mul s.zn s.grw).mul s.zn (s.grx.pow 2)).keep s.zn 4)).sub
      (((((lit 2368).mul s.zn (s.gra.pow 4)).mul s.zn s.grf).mul s.zn (s.grx.pow 3)).keep s.zn 4)).add
      (((((lit 480).mul s.zn (s.gra.pow 4)).mul s.zn s.grg).mul s.zn (s.grw.pow 2)).keep s.zn 4)).sub
      ((((((lit 1184).mul s.zn (s.gra.pow 4)).mul s.zn s.grg).mul s.zn s.grw).mul s.zn s.grx).keep s.zn 4)).add
      (((((lit 896).mul s.zn (s.gra.pow 4)).mul s.zn s.grg).mul s.zn (s.grx.pow 2)).keep s.zn 4)).sub
      (((((lit 11776).mul s.zn (s.gra.pow 4)).mul s.zn (s.grw.pow 5)).mul s.zn s.grx).keep s.zn 4)).add
      (((((lit 10720).mul s.zn (s.gra.pow 4)).mul s.zn (s.grw.pow 4)).mul s.zn (s.grx.pow 2)).keep s.zn 4)).add
      (((((lit 3392).mul s.zn (s.gra.pow 4)).mul s.zn (s.grw.pow 3)).mul s.zn (s.grx.pow 3)).keep s.zn 4)).sub
      (((((lit 11664).mul s.zn (s.gra.pow 4)).mul s.zn (s.grw.pow 2)).mul s.zn (s.grx.pow 4)).keep s.zn 4)).add
      (((((lit 7968).mul s.zn (s.gra.pow 4)).mul s.zn s.grw).mul s.zn (s.grx.pow 5)).keep s.zn 4)).sub
      ((((lit 1536).mul s.zn (s.gra.pow 4)).mul s.zn (s.grx.pow 6)).keep s.zn 4)).add
      (((((lit 912).mul s.zn (s.gra.pow 2)).mul s.zn (s.grd.pow 2)).mul s.zn (s.grv.pow 2)).keep s.zn 2)).sub
      (((((lit 240).mul s.zn (s.gra.pow 2)).mul s.zn s.grd).mul s.zn (s.grp.pow 2)).keep s.zn 2)).sub
      (((((((lit 1128).mul s.zn (s.gra.pow 2)).mul s.zn s.grd).mul s.zn s.grp).mul s.zn s.grv).mul s.zn s.grw).keep s.zn 2)).add
      (((((((lit 1376).mul s.zn (s.gra.pow 2)).mul s.zn s.grd).mul s.zn s.grp).mul s.zn s.grv).mul s.zn s.grx).keep s.zn 2)).sub
      ((((((lit 96).mul s.zn (s.gra.pow 2)).mul s.zn s.grd).mul s.zn s.grq).mul s.zn s.grv).keep s.zn 2)).add
      ((((((lit 120).mul s.zn (s.gra.pow 2)).mul s.zn s.grd).mul s.zn (s.grv.pow 2)).mul s.zn (s.grw.pow 2)).keep s.zn 2)).add
      (((((((lit 3352).mul s.zn (s.gra.pow 2)).mul s.zn s.grd).mul s.zn (s.grv.pow 2)).mul s.zn s.grw).mul s.zn s.grx).keep s.zn 2)).sub
      ((((((lit 2016).mul s.zn (s.gra.pow 2)).mul s.zn s.grd).mul s.zn (s.grv.pow 2)).mul s.zn (s.grx.pow 2)).keep s.zn 2)).sub
      ((((((lit 528).mul s.zn (s.gra.pow 2)).mul s.zn s.grf).mul s.zn s.grp).mul s.zn s.grv).keep s.zn 2)).sub
      ((((((lit 1152).mul s.zn (s.gra.pow 2)).mul s.zn s.grf).mul s.zn (s.grv.pow 2)).mul s.zn s.grw).keep s.zn 2)).add
      ((((((lit 1488).mul s.zn (s.gra.pow 2)).mul s.zn s.grf).mul s.zn (s.grv.pow 2)).mul s.zn s.grx).keep s.zn 2)).sub
      (((((lit 192).mul s.zn (s.gra.pow 2)).mul s.zn s.grg).mul s.zn (s.grv.pow 2)).keep s.zn 2)).sub
      (((((lit 604).mul s.zn (s.gra.pow 2)).mul s.zn (s.grp.pow 2)).mul s.zn (s.grw.pow 2)).keep s.zn 2)).add
      ((((((lit 856).mul s.zn (s.gra.pow 2)).mul s.zn (s.grp.pow 2)).mul s.zn s.grw).mul s.zn s.grx).keep s.zn 2)).sub
      (((((lit 688).mul s.zn (s.gra.pow 2)).mul s.zn (s.grp.pow 2)).mul s.zn (s.grx.pow 2)).keep s.zn 2)).sub
      ((((((lit 336).mul s.zn (s.gra.pow 2)).mul s.zn s.grp).mul s.zn s.grq).mul s.zn s.grw).keep s.zn 2)).add
      ((((((lit 720).mul s.zn (s.gra.pow 2)).mul s.zn s.grp).mul s.zn s.grq).mul s.zn s.grx).keep s.zn 2)).add
      (((((lit 48).mul s.zn (s.gra.pow 2)).mul s.zn s.grp).mul s.zn s.grr).keep s.zn 2)).sub
      ((((((lit 304).mul s.zn (s.gra.pow 2)).mul s.zn s.grp).mul s.zn s.grv).mul s.zn (s.grw.pow 3)).keep s.zn 2)).add
      (((((((lit 2112).mul s.zn (s.gra.pow 2)).mul s.zn s.grp).mul s.zn s.grv).mul s.zn (s.grw.pow 2)).mul s.zn s.grx).keep s.zn 2)).sub
      (((((((lit 944).mul s.zn (s.gra.pow 2)).mul s.zn s.grp).mul s.zn s.grv).mul s.zn s.grw).mul s.zn (s.grx.pow 2)).keep s.zn 2)).add
      ((((((lit 480).mul s.zn (s.gra.pow 2)).mul s.zn s.grp).mul s.zn s.grv).mul s.zn (s.grx.pow 3)).keep s.zn 2)).add
      ((((lit 48).mul s.zn (s.gra.pow 2)).mul s.zn (s.grq.pow 2)).keep s.zn 2)).sub
      ((((((lit 520).mul s.zn (s.gra.pow 2)).mul s.zn s.grq).mul s.zn s.grv).mul s.zn (s.grw.pow 2)).keep s.zn 2)).add
      (((((((lit 1168).mul s.zn (s.gra.pow 2)).mul s.zn s.grq).mul s.zn s.grv).mul s.zn s.grw).mul s.zn s.grx).keep s.zn 2)).sub
      ((((((lit 976).mul s.zn (s.gra.pow 2)).mul s.zn s.grq).mul s.zn s.grv).mul s.zn (s.grx.pow 2)).keep s.zn 2)).sub
      ((((((lit 264).mul s.zn (s.gra.pow 2)).mul s.zn s.grr).mul s.zn s.grv).mul s.zn s.grw).keep s.zn 2)).add
      ((((((lit 416).mul s.zn (s.gra.pow 2)).mul s.zn s.grr).mul s.zn s.grv).mul s.zn s.grx).keep s.zn 2)).add
      (((((lit 8).mul s.zn (s.gra.pow 2)).mul s.zn (s.grv.pow 2)).mul s.zn (s.grw.pow 4)).keep s.zn 2)).add
      ((((((lit 1520).mul s.zn (s.gra.pow 2)).mul s.zn (s.grv.pow 2)).mul s.zn (s.grw.pow 3)).mul s.zn s.grx).keep s.zn 2)).sub
      ((((((lit 3288).mul s.zn (s.gra.pow 2)).mul s.zn (s.grv.pow 2)).mul s.zn (s.grw.pow 2)).mul s.zn (s.grx.pow 2)).keep s.zn 2)).add
      ((((((lit 480).mul s.zn (s.gra.pow 2)).mul s.zn (s.grv.pow 2)).mul s.zn s.grw).mul s.zn (s.grx.pow 3)).keep s.zn 2)).sub
      (((lit 24).mul s.zn s.grd).mul s.zn (s.grv.pow 4))).add
      (((lit 468).mul s.zn (s.grp.pow 2)).mul s.zn (s.grv.pow 2))).add
      ((((lit 600).mul s.zn s.grp).mul s.zn (s.grv.pow 3)).mul s.zn s.grw)).sub
      ((((lit 696).mul s.zn s.grp).mul s.zn (s.grv.pow 3)).mul s.zn s.grx)).add
      (((lit 276).mul s.zn s.grq).mul s.zn (s.grv.pow 3))).sub
      (((lit 69).mul s.zn (s.grv.pow 4)).mul s.zn (s.grw.pow 2))).add
      ((((lit 6).mul s.zn (s.grv.pow 4)).mul s.zn s.grw).mul s.zn s.grx)).add
      (((lit 96).mul s.zn (s.grv.pow 4)).mul s.zn (s.grx.pow 2))))
  simpa only [Nat.cast_ofNat,Nat.cast_one,add_zero,zero_add,sub_zero,zero_sub,neg_zero,mul_zero] using u

end CommonTC
end QSR.Integration.Ord.AxisField.Lower
