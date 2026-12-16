import FinalW1k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
noncomputable def face0W1l {F : Type} [Field F] (x y z : F) :=
  480*x^4 - 1680*x^3*y + 3548*x^2*y^2 - 3529*x*y^3 + 1688*y^4 - 10*z

noncomputable def face1W1l {F : Type} [Field F] (x y z : F) :=
  11520*x^5 - 50400*x^4*y + 126640*x^3*y^2 - 174802*x^2*y^3 + 140240*x*y^4 - 60*x*z - 48488*y^5 - 16*y*z

noncomputable def face2W1l {F : Type} [Field F] (x y z : F) :=
  345600*x^6 - 1814400*x^5*y + 5315840*x^4*y^2 - 9227328*x^3*y^3 + 10145086*x^2*y^4 - 720*x^2*z - 6431152*x*y^5 + 60*x*y*z + 1849240*y^6 - 312*y^2*z

theorem ruleW1l {F : Type} [Field F] [CharZero F] {x y z : F}
    (h0 : face0W1l x y z = 0) (h1 : face1W1l x y z = 0) (h2 : face2W1l x y z = 0) :
    x=0 ∧ y=0 ∧ z=0 := by
  unfold face0W1l at h0
  unfold face1W1l at h1
  unfold face2W1l at h2
  have e0 : 8640*x^5 - 41088*x^4*y + 108040*x^3*y^2 - 796524*x^2*y^3/5 + 678792*x*y^4/5 - 255944*y^5/5=0 := by
    linear_combination h1 + (-60*x - 16*y)*h0/10
  have e1 : 311040*x^6 - 1690560*x^5*y + 5035328*x^4*y^2 - 8899536*x^3*y^3 + 49458392*x^2*y^4/5 - 31554596*x*y^5/5 + 8982872*y^6/5=0 := by
    linear_combination h2 + (-720*x^2 + 60*x*y - 312*y^2)*h0/10
  have ey : y=0 := by
    by_contra ny
    apply mul_ne_zero (show (441398712907673183254769261264232:F)≠0 by norm_num) (pow_ne_zero 10 ny)
    linear_combination (-204300223860165409389816014400*x^5 + 963716255959858912121186163600*x^4*y - 2386462025916890082999070965680*x^3*y^2 + 3271186429074281377518487794460*x^2*y^3 - 2493701530766064184163652781194*x*y^4 + 804008076365054453580958251187*y^5)*e0 + (5675006218337928038606000400*x^4 - 22912993624570118688239611680*x^3*y + 48152949464147832318848893150*x^2*y^2 - 50472936972497394107537342873*x*y^3 + 23153846193257107858555551604*y^4)*e1
  subst y
  have ex : x=0 := by
    by_contra nx
    apply pow_ne_zero 5 nx
    linear_combination e0/(8640)
  subst x
  exact ⟨rfl,rfl,by linear_combination -h0/10⟩

end QSR.Integration.Ord.AxisField.Lower
