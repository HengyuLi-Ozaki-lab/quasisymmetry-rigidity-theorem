import DataW2b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 105000000
set_option maxRecDepth 54000


variable {F : Type} [Field F] {a z t v b w l j7 j8 p c q e Q E : F}

private theorem hW2b (t v a b w p c q e Q E : F) :
    motionHW2 t a b w v p c q e Q E =
    (40*t*(a*b+w^2)-96*(t*v))*radialW2b a (t*v) p c q e+
    24*a^2*(t*v)*angleW2b p c q e Q E := by
  unfold motionHW2 polyHW2 valH0W2 valH1W2 valH2W2 valH3W2 radialW2b angleW2b
  ring

private theorem gW2b (t v a b w l j7 j8 p c q e Q E : F) :
    motionGW2 t a b w l j7 j8 v p c q e Q E =
    16*reducedW2b a (t*v) p c q e Q E+
    24*a^2*(t*v)*t*(a*b-2*w^2)*angleW2b p c q e Q E+
    12*t*(a*j7-7*a*l*w-2*j8*w)*
      (rateW2b a (t*v) p c q e Q E+(4*p-2)*radialW2b a (t*v) p c q e)-
    192*a*l*w*t*radialW2b a (t*v) p c q e := by
  unfold motionGW2 polyGW2 valG0W2 valG1W2 valG2W2 valG3W2 valG4W2 valG5W2 valG6W2 valG7W2
    radialW2b rateW2b angleW2b reducedW2b
  ring

private theorem observeW2b (a z p c q e Q E : F) :
    3*quadraticW2b a z p c q =
      z^2*((a^2+z^2)*reducedW2b a z p c q e Q E-
        a^2*(a^2*(3*p+14)-12*z^2)*(rateW2b a z p c q e Q E-z^2*angleW2b p c q e Q E)-
        a^2*z^2*(3*c+26)*(rateW2b a z p c q e Q E+a^2*angleW2b p c q e Q E))-
        factorW2b a z p c q e*radialW2b a z p c q e := by
  unfold quadraticW2b linearW2b constantW2b factorW2b radialW2b rateW2b angleW2b reducedW2b
  ring

/-- No division by the squared length is needed for this projection. -/
theorem eliminateW2b [CharZero F] (na : a ≠ 0) (nz : t*v ≠ 0)
    (P : radialW2b a (t*v) p c q e=0) (DP : rateW2b a (t*v) p c q e Q E=0)
    (H : motionHW2 t a b w v p c q e Q E=0)
    (G : motionGW2 t a b w l j7 j8 v p c q e Q E=0) :
    angleW2b p c q e Q E=0 ∧ reducedW2b a (t*v) p c q e Q E=0 ∧
    quadraticW2b a (t*v) p c q=0 := by
  rw [hW2b,P,mul_zero,zero_add] at H
  have j := (mul_eq_zero.mp H).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 na)) nz)
  rw [gW2b,j,DP,P] at G
  simp only [mul_zero,add_zero,sub_zero] at G
  have k := (mul_eq_zero.mp G).resolve_left (by norm_num)
  refine ⟨j,k,?_⟩
  have obs := observeW2b a (t*v) p c q e Q E
  rw [j,k,DP,P] at obs
  simp only [mul_zero,add_zero,sub_zero] at obs
  exact (mul_eq_zero.mp obs).resolve_left (by norm_num)

end QSR.Integration.Ord.AxisField.Lower

