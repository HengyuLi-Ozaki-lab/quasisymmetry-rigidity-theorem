import FormsW1e
import AlgebraW2b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 440000000
set_option maxRecDepth 96000

variable {F : Type} [Field F] [CharZero F]

omit [CharZero F] in
private theorem observeW1e (a z p c q e Q E : F) :
    3*quadraticW2b a z p c q =
      z^2*((a^2+z^2)*reducedW2b a z p c q e Q E-
        a^2*(a^2*(3*p+14)-12*z^2)*(rateW2b a z p c q e Q E-z^2*angleW2b p c q e Q E)-
        a^2*z^2*(3*c+26)*(rateW2b a z p c q e Q E+a^2*angleW2b p c q e Q E))-
        factorW2b a z p c q e*radialW2b a z p c q e := by
  unfold quadraticW2b linearW2b constantW2b factorW2b radialW2b rateW2b angleW2b reducedW2b
  ring

theorem fitW1e {u d f m y z t p c q e Q E : F} (nu : u ≠ 0)
    (face : FaceW1c u d f m y z)
    (rr : rW1e u d f m y z t=0)
    (gg : gW1e u d f m y z t=0)
    (hd : d=(c-p-3)*u)
    (hf : f=(e-q+(c-p-3)*(c-p-4))*u)
    (hm : m=(E-Q+(3*(c-p)-12)*(e-q)+(c-p-3)*(c-p-4)*(c-p-5))*u)
    (ht : t=Q+(4*y-1)*q+(3*y-2)*z) (hz : z=q-y+2*y^2) (hy : y=p+1) :
    radialW2b 1 (u/2) p c q e=0 ∧ rateW2b 1 (u/2) p c q e Q E=0 ∧
    angleW2b p c q e Q E=0 ∧ quadraticW2b 1 (u/2) p c q=0 := by
  subst d f m t z y
  obtain ⟨P,H,-⟩ := face
  have rad : radialW2b 1 (u/2) p c q e=0 := by
    unfold radialW2b
    linear_combination P/4
  have ang : angleW2b p c q e Q E=0 := by
    apply mul_left_cancel₀ nu
    unfold angleW2b
    linear_combination H
  have rate : rateW2b 1 (u/2) p c q e Q E=0 := by
    unfold rateW2b
    unfold radialW2b at rad
    unfold rW1e at rr
    linear_combination rr/4 - 4*p*rad
  have red : reducedW2b 1 (u/2) p c q e Q E=0 := by
    unfold reducedW2b
    unfold radialW2b at rad
    unfold gW1e at gg
    linear_combination gg/16 - (69/4)*u^2*rad
  refine ⟨rad,rate,ang,?_⟩
  have obs := observeW1e 1 (u/2) p c q e Q E
  rw [ang,red,rate,rad] at obs
  simp only [mul_zero,add_zero,sub_zero] at obs
  exact (mul_eq_zero.mp obs).resolve_left (by norm_num)

theorem coordinatesW1e {u d f m y z t : F} (nu : u ≠ 0)
    (face : FaceW1c u d f m y z)
    (rr : rW1e u d f m y z t=0)
    (gg : gW1e u d f m y z t=0) :
    let Z := u/2
    let p := y-1
    let c := p+3+d/u
    let q := y+z-2*y^2
    let Q := t-(3*y-2)*z-(4*y-1)*q
    let e := q+f/u-(d/u)*(d/u-1)
    let E := Q+m/u-(3*(d/u)-3)*(e-q)-(d/u)*(d/u-1)*(d/u-2)
    radialW2b 1 Z p c q e=0 ∧ rateW2b 1 Z p c q e Q E=0 ∧
    angleW2b p c q e Q E=0 ∧ quadraticW2b 1 Z p c q=0 := by
  intro Z p c q Q e E
  refine fitW1e nu face rr gg ?_ ?_ ?_ ?_ ?_ ?_
  · unfold c; field_simp; ring
  · unfold c e; field_simp; ring
  · unfold c E
    linear_combination -(div_mul_cancel₀ m nu)
  · unfold Q; ring
  · unfold q; ring
  · unfold p; ring

end QSR.Integration.Ord.AxisField.Lower
