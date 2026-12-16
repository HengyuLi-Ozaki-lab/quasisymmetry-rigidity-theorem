import ShiftGd
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShearGd
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGc
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 80000000
set_option maxRecDepth 65000
attribute [local instance] czW1f

section
variable {F : Type} [Field F]

noncomputable def Xi (a b ℓ p r : F) := 4*p-2*b*r/a-b*ℓ

noncomputable def lin (a κ i v : F) := -8*i*a*κ^4*(v-1)*(2*v+3)

noncomputable def relR (a b ℓ p q r κ i t : F) :=
  -κ^4*((4*a*p-2*b*r-a*b*ℓ+4*a)*κ^2-2*a*ℓ^2+12*i*a*q-16*i*a*t)

noncomputable def relH (a b ℓ p q r κ i t : F) :=
  3*i*κ^4*((4*a*p-2*b*r-a*b*ℓ-6*a)*κ^2+8*a*ℓ^2-48*i*a*q-272*i*a*t)

noncomputable def relG (a b ℓ p q r κ i t : F) :=
  -κ^4*(a*((68*(4*a*p-2*b*r-a*b*ℓ)+122*a)*κ^2-58*a*ℓ^2+348*i*a*q-2264*i*a*t)
    +3*κ^2*ℓ*((4*a*p-2*b*r-a*b*ℓ+4*a)*κ^2-2*a*ℓ^2+12*i*a*q-16*i*a*t))

variable [CharZero F] {a b ℓ p q r κ i t v : F}

theorem nonroot (sq : i^2= -1) : i≠0 := by
  intro h
  rw [h] at sq
  norm_num at sq

theorem first (na : a≠0) (nk : κ≠0) (sq : i^2= -1)
    (left : PosIW1i (1-v)) (right : PosIW1i (1+v))
    (h : lin a κ i v=0) : False := by
  have m : v-1≠0 := by
    obtain ⟨u,hu,hv⟩ := left
    rw [←neg_sub 1 v,hv]
    exact neg_ne_zero.mpr (Rat.cast_ne_zero.mpr hu.ne')
  have n : 2*v+3≠0 := by
    obtain ⟨u,hu,hv⟩ := right
    have d : ((2*u+1:ℚ):F) ≠0 := Rat.cast_ne_zero.mpr (by positivity)
    push_cast at d
    rw [show 2*v+3=2*(1+v)+1 by ring,hv]
    exact d
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (by norm_num : (-8:F)≠0) (nonroot sq)) na) (pow_ne_zero _ nk)) m) n h

theorem algebra (na : a≠0) (nk : κ≠0) (sq : i^2= -1)
    (hr : relR a b ℓ p q r κ i t=0)
    (hh : relH a b ℓ p q r κ i t=0)
    (hg : relG a b ℓ p q r κ i t=0) :
    -t = i*κ^2*(Xi a b ℓ p r+4)/16-3*q/4-i*ℓ^2/8 ∧
    (8*Xi a b ℓ p r+37)*κ^2=21*(ℓ^2-6*i*q) ∧
    Xi a b ℓ p r=74/19 ∧ κ^2=57/185*(ℓ^2-6*i*q) := by
  let ξ := Xi a b ℓ p r
  have ax : a*ξ=4*a*p-2*b*r-a*b*ℓ := by unfold ξ Xi;field_simp;ring
  have rr : (ξ+4)*κ^2-2*ℓ^2+12*i*q-16*i*t=0 := by
    apply (mul_eq_zero.mp (show -κ^4*a*((ξ+4)*κ^2-2*ℓ^2+12*i*q-16*i*t)=0 by
      unfold relR at hr
      linear_combination hr-κ^6*ax)).resolve_left (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ nk)) na)
  have h0 : (ξ-6)*κ^2+8*ℓ^2-48*i*q-272*i*t=0 := by
    apply (mul_eq_zero.mp (show 3*i*κ^4*a*((ξ-6)*κ^2+8*ℓ^2-48*i*q-272*i*t)=0 by
      unfold relH at hh
      linear_combination hh+3*i*κ^6*ax)).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (nonroot sq)) (pow_ne_zero _ nk)) na)
  have g0 : (68*ξ+122)*κ^2-58*ℓ^2+348*i*q-2264*i*t=0 := by
    apply (mul_eq_zero.mp (show -κ^4*a^2*((68*ξ+122)*κ^2-58*ℓ^2+348*i*q-2264*i*t)=0 by
      unfold relR at hr
      unfold relG at hg
      linear_combination hg-3*κ^2*ℓ*hr-68*a*κ^6*ax)).resolve_left
        (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ nk)) (pow_ne_zero _ na))
  have force : (8*ξ+37)*κ^2=21*(ℓ^2-6*i*q) := by linear_combination (17*rr-h0)/2
  have sep : ξ=74/19 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 nk)
    linear_combination (42*g0-5943*rr+450*force)/513
  refine ⟨?_,force,sep,?_⟩
  · change -t = i*κ^2*(ξ+4)/16-3*q/4-i*ℓ^2/8
    linear_combination -i/16*rr+(3*q/4-t)*sq
  · rw [sep] at force
    linear_combination 19/1295*force

end
end QSR.Integration.Ord.AxisField.Lower.ShearGd
