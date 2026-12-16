import Assembly40

/-! The mixed cubic row recovers the pure binormal component from Q.
After the derivative and rot₀ cancel, the remaining linear form on the
two cubic position columns has the following measured value. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
attribute [local instance] axisModule subModuleSelf subModuleBase

noncomputable def xForm (Q k j a b d e t xn xv yn yv : K)
    (u : Fin 4 → K) (v : Fin 3 → K) :=
  let H := (Q/a + (u 1/k + k*j*v 0))/(3*k)
  u 1*d/k^2 - (d*j+k*e)*v 0 -
    3*(k*(t*u 0+b*v 0)-(yn*u 0+yv*H)) - (xn*u 1+xv*v 0) +
    (0-t*v 0+2*b*u 2-3*a*u 0)/k + k*j*(t*u 1+2*b*v 1-3*a*H) + 3*d*H

theorem force_x_algebra (Q k j a b d e t X Z : K) (hk : k ≠ 0) (ha : a ≠ 0) :
    let x := (4*k/a)*d+(-4*k^2*j)
    let y := (2*k^4/a)*e+(2*k^4*(b/a+j^2)-2)
    let c := j*k^2
    forced (xForm Q) k j a b d e t X Z =
      x/(2*k^2)*Q + a^2/(8*k^8)*((1-c^2)*(x*Z-y*X)+2*c*(x*X+y*Z)) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  intro x y c
  have u0 : re3 k c X Z 0 = (1-3*c^2)*X+(c^3-3*c)*Z := rfl
  have u1 : re3 k c X Z 1 = 3*k^2*(-2*c*X+(c^2-1)*Z) := rfl
  have u2 : re3 k c X Z 2 = 3*k^4*(-X+c*Z) := rfl
  have v0 : im3 k c X Z 0 = 3*k^2*((1-c^2)*X-2*c*Z) := rfl
  have v1 : im3 k c X Z 1 = 3*k^4*(-c*X-Z) := rfl
  dsimp only [c] at u0 u1 u2 v0 v1
  simp only [forced,xForm,u0,u1,u2,v0,v1,x,y,c]
  field_simp (config := { maxDischargeDepth := 85 }) [hk,ha]
  ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

open private force_formula from MarkedForce35

theorem x_on_mark (mf : MeasuredFiber h f) :
    let X := Xlead h r 3
    let Z := Ylead h r 3
    let c := tilt h
    onMark h r (xForm (primitiveX h r)) =
      f.x/(2*k h^2)*primitiveX h r +
      (fr h r).a^2/(8*k h^8)*((1-c^2)*(f.x*Z-f.y*X)+2*c*(f.x*X+f.y*Z)) := by
  intro X Z c
  have ha : (fr h r).a ≠ 0 := (map_ne_zero realInclusion).mpr m.a_ne
  have e := force_x_algebra (primitiveX h r) (k h) (j h) (fr h r).a (fr h r).b
    (δ (k h)) (δ (j h)) ((fr h r).τ ()) X Z (coeff h r).hk ha
  obtain ⟨xx,yy⟩ := measured_xy h r f mf
  rw [force_formula, xx, yy]
  exact e

end QSR.Integration.Ord.AxisField.Third
