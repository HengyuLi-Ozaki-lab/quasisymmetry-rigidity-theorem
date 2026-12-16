import Substitute35

/-! Contract the two cubic forced forms after substituting the measured
principal position. The auxiliary variable t cancels identically. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 5500000
attribute [local instance] axisModule subModuleSelf subModuleBase

theorem forced_forms (k j a b d e t X Z : K) (hk : k ≠ 0) (ha : a ≠ 0) :
    let x := (4*k/a)*d+(-4*k^2*j)
    let y := (2*k^4/a)*e+(2*k^4*(b/a+j^2)-2)
    forced yForm k j a b d e t X Z = a^2/(8*k^4)*(x*Z-y*X) ∧
    forced eForm k j a b d e t X Z - j*forced yForm k j a b d e t X Z =
      -2*(a^2/(16*k^6))*(x*X+y*Z) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  intro x y
  have u1 : re3 k (j*k^2) X Z 1 = 3*k^2*(-2*(j*k^2)*X+((j*k^2)^2-1)*Z) := rfl
  have u2 : re3 k (j*k^2) X Z 2 = 3*k^4*(-X+(j*k^2)*Z) := rfl
  have u3 : re3 k (j*k^2) X Z 3 = k^6*Z := rfl
  have v0 : im3 k (j*k^2) X Z 0 = 3*k^2*((1-(j*k^2)^2)*X-2*(j*k^2)*Z) := rfl
  have v1 : im3 k (j*k^2) X Z 1 = 3*k^4*(-(j*k^2)*X-Z) := rfl
  have v2 : im3 k (j*k^2) X Z 2 = -k^6*X := rfl
  have yy : forced yForm k j a b d e t X Z = a^2/(8*k^4)*(x*Z-y*X) := by
    simp only [forced,yForm,u2,u3,v0,v1,v2,x,y]
    field_simp (config := { maxDischargeDepth := 60 }) [hk,ha]
    ring
  refine ⟨yy,?_⟩
  rw [yy]
  simp only [forced,eForm,u1,u2,u3,v0,v1,v2,x,y]
  field_simp (config := { maxDischargeDepth := 60 }) [hk,ha]
  ring

end QSR.Integration.Ord.AxisField.Third
