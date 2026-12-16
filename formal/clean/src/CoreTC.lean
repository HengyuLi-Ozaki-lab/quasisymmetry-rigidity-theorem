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

noncomputable def faceCore {F : Type} [Field F] (a c l w p6 p8 x d f v p q Z : F) : F :=
  ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((-480)*(a^4))*(d^2))*p6)*Z^2)+(((912*(a^4))*(d^2))*Z^2))+(((((768*(a^4))*d)*p6)*(w^2))*Z^2))-((((((2736*(a^4))*d)*p6)*w)*x)*Z^2))+(((((960*(a^4))*d)*p6)*(x^2))*Z^2))+((((224*(a^4))*d)*(w^2))*Z^2))+(((((2720*(a^4))*d)*w)*x)*Z^2))-((((560*(a^4))*d)*(x^2))*Z^2))+(((((480*(a^4))*f)*p6)*w)*Z^2))-(((((480*(a^4))*f)*p6)*x)*Z^2))-((((960*(a^4))*f)*w)*Z^2))+((((1232*(a^4))*f)*x)*Z^2))+((((304*(a^4))*p6)*(w^4))*Z^2))-(((((1984*(a^4))*p6)*(w^3))*x)*Z^2))+(((((1520*(a^4))*p6)*(w^2))*(x^2))*Z^2))-(((((240*(a^4))*p6)*w)*(x^3))*Z^2))+(((976*(a^4))*(w^4))*Z^2))+((((1664*(a^4))*(w^3))*x)*Z^2))-((((2464*(a^4))*(w^2))*(x^2))*Z^2))+((((432*(a^4))*w)*(x^3))*Z^2))+(((192*(a^4))*(x^4))*Z^2))-((((((132*(a^3))*c)*d)*l)*(w^2))*Z^2))+(((((((144*(a^3))*c)*d)*l)*w)*x)*Z^2))-(((((76*(a^3))*c)*l)*(w^4))*Z^2))+((((((16*(a^3))*c)*l)*(w^3))*x)*Z^2))+((((((40*(a^3))*c)*l)*(w^2))*(x^2))*Z^2))+(((((288*(a^2))*c)*(d^2))*p8)*Z^2))-((((((408*(a^2))*c)*d)*p8)*(w^2))*Z^2))+(((((((1584*(a^2))*c)*d)*p8)*w)*x)*Z^2))-((((((576*(a^2))*c)*d)*p8)*(x^2))*Z^2))-((((((288*(a^2))*c)*f)*p8)*w)*Z^2))+((((((288*(a^2))*c)*f)*p8)*x)*Z^2))-(((((152*(a^2))*c)*p8)*(w^4))*Z^2))+((((((1184*(a^2))*c)*p8)*(w^3))*x)*Z^2))-((((((928*(a^2))*c)*p8)*(w^2))*(x^2))*Z^2))+((((((144*(a^2))*c)*p8)*w)*(x^3))*Z^2))+(((132*(a^2))*d)*(v^2)))-(((120*(a^2))*(p^2))*p6))+((288*(a^2))*(p^2)))-(((((444*(a^2))*p)*p6)*v)*w))+(((((240*(a^2))*p)*p6)*v)*x))+((((636*(a^2))*p)*v)*w))-((((456*(a^2))*p)*v)*x))-((((120*(a^2))*p6)*q)*v))-((((132*(a^2))*p6)*(v^2))*(w^2)))-(((((60*(a^2))*p6)*(v^2))*w)*x))+(((300*(a^2))*q)*v))-(((252*(a^2))*(v^2))*(w^2)))+((((516*(a^2))*(v^2))*w)*x))+(((48*(a^2))*(v^2))*(x^2)))+((((((36*a)*c)*l)*p)*v)*w))+(((((48*a)*c)*l)*(v^2))*(w^2)))+(((72*c)*(p^2))*p8))+(((((252*c)*p)*p8)*v)*w))-(((((144*c)*p)*p8)*v)*x))+((((72*c)*p8)*q)*v))+((((60*c)*p8)*(v^2))*(w^2)))+(((((36*c)*p8)*(v^2))*w)*x))

theorem pickCore (s : Env O η z Z) :
    Gr O η z 4 2 (gCoreW0m s.a s.c s.l s.w s.p6 s.p8 s.x s.d s.f s.v s.p s.q) (faceCore s.a₀ s.c₀ s.l₀ s.w₀ s.p6₀ s.p8₀ s.x₀ s.d₀ s.f₀ s.v₀ s.p₀ s.q₀ Z) := by
  have lit := Gr.lit O η z
  have u := ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((lit 480).neg.mul s.zn (s.gra.pow 4)).mul s.zn (s.grd.pow 2)).mul s.zn s.grp6).keep s.zn 2).add
      ((((lit 912).mul s.zn (s.gra.pow 4)).mul s.zn (s.grd.pow 2)).keep s.zn 2)).add
      ((((((lit 768).mul s.zn (s.gra.pow 4)).mul s.zn s.grd).mul s.zn s.grp6).mul s.zn (s.grw.pow 2)).keep s.zn 2)).sub
      (((((((lit 2736).mul s.zn (s.gra.pow 4)).mul s.zn s.grd).mul s.zn s.grp6).mul s.zn s.grw).mul s.zn s.grx).keep s.zn 2)).add
      ((((((lit 960).mul s.zn (s.gra.pow 4)).mul s.zn s.grd).mul s.zn s.grp6).mul s.zn (s.grx.pow 2)).keep s.zn 2)).add
      (((((lit 224).mul s.zn (s.gra.pow 4)).mul s.zn s.grd).mul s.zn (s.grw.pow 2)).keep s.zn 2)).add
      ((((((lit 2720).mul s.zn (s.gra.pow 4)).mul s.zn s.grd).mul s.zn s.grw).mul s.zn s.grx).keep s.zn 2)).sub
      (((((lit 560).mul s.zn (s.gra.pow 4)).mul s.zn s.grd).mul s.zn (s.grx.pow 2)).keep s.zn 2)).add
      ((((((lit 480).mul s.zn (s.gra.pow 4)).mul s.zn s.grf).mul s.zn s.grp6).mul s.zn s.grw).keep s.zn 2)).sub
      ((((((lit 480).mul s.zn (s.gra.pow 4)).mul s.zn s.grf).mul s.zn s.grp6).mul s.zn s.grx).keep s.zn 2)).sub
      (((((lit 960).mul s.zn (s.gra.pow 4)).mul s.zn s.grf).mul s.zn s.grw).keep s.zn 2)).add
      (((((lit 1232).mul s.zn (s.gra.pow 4)).mul s.zn s.grf).mul s.zn s.grx).keep s.zn 2)).add
      (((((lit 304).mul s.zn (s.gra.pow 4)).mul s.zn s.grp6).mul s.zn (s.grw.pow 4)).keep s.zn 2)).sub
      ((((((lit 1984).mul s.zn (s.gra.pow 4)).mul s.zn s.grp6).mul s.zn (s.grw.pow 3)).mul s.zn s.grx).keep s.zn 2)).add
      ((((((lit 1520).mul s.zn (s.gra.pow 4)).mul s.zn s.grp6).mul s.zn (s.grw.pow 2)).mul s.zn (s.grx.pow 2)).keep s.zn 2)).sub
      ((((((lit 240).mul s.zn (s.gra.pow 4)).mul s.zn s.grp6).mul s.zn s.grw).mul s.zn (s.grx.pow 3)).keep s.zn 2)).add
      ((((lit 976).mul s.zn (s.gra.pow 4)).mul s.zn (s.grw.pow 4)).keep s.zn 2)).add
      (((((lit 1664).mul s.zn (s.gra.pow 4)).mul s.zn (s.grw.pow 3)).mul s.zn s.grx).keep s.zn 2)).sub
      (((((lit 2464).mul s.zn (s.gra.pow 4)).mul s.zn (s.grw.pow 2)).mul s.zn (s.grx.pow 2)).keep s.zn 2)).add
      (((((lit 432).mul s.zn (s.gra.pow 4)).mul s.zn s.grw).mul s.zn (s.grx.pow 3)).keep s.zn 2)).add
      ((((lit 192).mul s.zn (s.gra.pow 4)).mul s.zn (s.grx.pow 4)).keep s.zn 2)).sub
      (((((((lit 132).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grd).mul s.zn s.grl).mul s.zn (s.grw.pow 2)).keep s.zn 2)).add
      ((((((((lit 144).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grd).mul s.zn s.grl).mul s.zn s.grw).mul s.zn s.grx).keep s.zn 2)).sub
      ((((((lit 76).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grl).mul s.zn (s.grw.pow 4)).keep s.zn 2)).add
      (((((((lit 16).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grl).mul s.zn (s.grw.pow 3)).mul s.zn s.grx).keep s.zn 2)).add
      (((((((lit 40).mul s.zn (s.gra.pow 3)).mul s.zn s.grc).mul s.zn s.grl).mul s.zn (s.grw.pow 2)).mul s.zn (s.grx.pow 2)).keep s.zn 2)).add
      ((((((lit 288).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn (s.grd.pow 2)).mul s.zn s.grp8).keep s.zn 2)).sub
      (((((((lit 408).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn s.grd).mul s.zn s.grp8).mul s.zn (s.grw.pow 2)).keep s.zn 2)).add
      ((((((((lit 1584).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn s.grd).mul s.zn s.grp8).mul s.zn s.grw).mul s.zn s.grx).keep s.zn 2)).sub
      (((((((lit 576).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn s.grd).mul s.zn s.grp8).mul s.zn (s.grx.pow 2)).keep s.zn 2)).sub
      (((((((lit 288).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn s.grf).mul s.zn s.grp8).mul s.zn s.grw).keep s.zn 2)).add
      (((((((lit 288).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn s.grf).mul s.zn s.grp8).mul s.zn s.grx).keep s.zn 2)).sub
      ((((((lit 152).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn s.grp8).mul s.zn (s.grw.pow 4)).keep s.zn 2)).add
      (((((((lit 1184).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn s.grp8).mul s.zn (s.grw.pow 3)).mul s.zn s.grx).keep s.zn 2)).sub
      (((((((lit 928).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn s.grp8).mul s.zn (s.grw.pow 2)).mul s.zn (s.grx.pow 2)).keep s.zn 2)).add
      (((((((lit 144).mul s.zn (s.gra.pow 2)).mul s.zn s.grc).mul s.zn s.grp8).mul s.zn s.grw).mul s.zn (s.grx.pow 3)).keep s.zn 2)).add
      ((((lit 132).mul s.zn (s.gra.pow 2)).mul s.zn s.grd).mul s.zn (s.grv.pow 2))).sub
      ((((lit 120).mul s.zn (s.gra.pow 2)).mul s.zn (s.grp.pow 2)).mul s.zn s.grp6)).add
      (((lit 288).mul s.zn (s.gra.pow 2)).mul s.zn (s.grp.pow 2))).sub
      ((((((lit 444).mul s.zn (s.gra.pow 2)).mul s.zn s.grp).mul s.zn s.grp6).mul s.zn s.grv).mul s.zn s.grw)).add
      ((((((lit 240).mul s.zn (s.gra.pow 2)).mul s.zn s.grp).mul s.zn s.grp6).mul s.zn s.grv).mul s.zn s.grx)).add
      (((((lit 636).mul s.zn (s.gra.pow 2)).mul s.zn s.grp).mul s.zn s.grv).mul s.zn s.grw)).sub
      (((((lit 456).mul s.zn (s.gra.pow 2)).mul s.zn s.grp).mul s.zn s.grv).mul s.zn s.grx)).sub
      (((((lit 120).mul s.zn (s.gra.pow 2)).mul s.zn s.grp6).mul s.zn s.grq).mul s.zn s.grv)).sub
      (((((lit 132).mul s.zn (s.gra.pow 2)).mul s.zn s.grp6).mul s.zn (s.grv.pow 2)).mul s.zn (s.grw.pow 2))).sub
      ((((((lit 60).mul s.zn (s.gra.pow 2)).mul s.zn s.grp6).mul s.zn (s.grv.pow 2)).mul s.zn s.grw).mul s.zn s.grx)).add
      ((((lit 300).mul s.zn (s.gra.pow 2)).mul s.zn s.grq).mul s.zn s.grv)).sub
      ((((lit 252).mul s.zn (s.gra.pow 2)).mul s.zn (s.grv.pow 2)).mul s.zn (s.grw.pow 2))).add
      (((((lit 516).mul s.zn (s.gra.pow 2)).mul s.zn (s.grv.pow 2)).mul s.zn s.grw).mul s.zn s.grx)).add
      ((((lit 48).mul s.zn (s.gra.pow 2)).mul s.zn (s.grv.pow 2)).mul s.zn (s.grx.pow 2))).add
      (((((((lit 36).mul s.zn s.gra).mul s.zn s.grc).mul s.zn s.grl).mul s.zn s.grp).mul s.zn s.grv).mul s.zn s.grw)).add
      ((((((lit 48).mul s.zn s.gra).mul s.zn s.grc).mul s.zn s.grl).mul s.zn (s.grv.pow 2)).mul s.zn (s.grw.pow 2))).add
      ((((lit 72).mul s.zn s.grc).mul s.zn (s.grp.pow 2)).mul s.zn s.grp8)).add
      ((((((lit 252).mul s.zn s.grc).mul s.zn s.grp).mul s.zn s.grp8).mul s.zn s.grv).mul s.zn s.grw)).sub
      ((((((lit 144).mul s.zn s.grc).mul s.zn s.grp).mul s.zn s.grp8).mul s.zn s.grv).mul s.zn s.grx)).add
      (((((lit 72).mul s.zn s.grc).mul s.zn s.grp8).mul s.zn s.grq).mul s.zn s.grv)).add
      (((((lit 60).mul s.zn s.grc).mul s.zn s.grp8).mul s.zn (s.grv.pow 2)).mul s.zn (s.grw.pow 2))).add
      ((((((lit 36).mul s.zn s.grc).mul s.zn s.grp8).mul s.zn (s.grv.pow 2)).mul s.zn s.grw).mul s.zn s.grx))
  simpa only [Nat.cast_ofNat,Nat.cast_one,add_zero,zero_add,sub_zero,zero_sub,neg_zero,mul_zero] using u

end CommonTC
end QSR.Integration.Ord.AxisField.Lower
