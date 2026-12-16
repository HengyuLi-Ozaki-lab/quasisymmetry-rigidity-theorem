import JetsW1j
import SlotsHW1j
import FormsHW1j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
theorem recoverHW1j (ii w a c l p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16
    k t e x d f g v p q r A L M J Y : K)
    (nk : k≠0) (ne : e≠0) (unit : k*t=1) (hx : e*x=1) (hc : 2*a*ii=A)
    (hL : L=v-A*(x-w)-a^2*t^2)
    (hM : M=p-A*(d-w1J c w t v)+2*a^2*x*t^2)
    (hJ : J=q-A*(f-w2J c w t x v p)-a^2*(4*x^2-2*d)*t^2)
    (hY : Y=r-A*(g-w3J c w t x d v p q)-a^2*(-8*x^3+12*x*d-2*f)*t^2) :
    let s := e*k^2
    let σ := slotsHW1j ii w a c l p5 p6 p7 p8 (e*k) (e^2*d) (e^3*f) (e^4*g)
      t p9 p10 p11 p12 p13 p14 p15 p16 (L/s) (e*M/s) (e^2*J/s) (e^3*Y/s)
    eHW1j.eval σ = e ∧ U0HW1j.eval σ = e*v ∧ U1HW1j.eval σ = e^2*p ∧
    U2HW1j.eval σ = e^3*q ∧ U3HW1j.eval σ = e^4*r := by
  intro s σ
  have clean (y : K) : (e*k)^2*(y/s)=e*y := by
    unfold s
    field_simp
    <;> ring
  have he : eHW1j.eval σ=e := by
    rw [eHW1j_eval]
    change e*k*t=e
    rw [mul_assoc,unit,mul_one]
  have ha : AHW1j.eval σ=A := by
    rw [AHW1j_eval]
    exact hc
  have u0 : U0HW1j.eval σ=e*v := by
    rw [U0HW1j_eval,he,ha]
    change A*(1-e*w)+a^2*e*t^2+(e*k)^2*(L/s)=e*v
    rw [clean,hL]
    linear_combination -A*hx
  have d1 : D1HW1j.eval σ=e^2*w1J c w t v := by
    rw [D1HW1j_eval,he,u0]
    change e*(e*v*t^2-e*(w^2+c))=_
    unfold w1J
    ring
  have u1 : U1HW1j.eval σ=e^2*p := by
    rw [U1HW1j_eval,he,ha,d1]
    change A*(e^2*d-e^2*w1J c w t v)-2*a^2*e*t^2+(e*k)^2*(e*M/s)=e^2*p
    rw [clean,hM]
    linear_combination 2*a^2*e*t^2*hx
  have d2 : D2HW1j.eval σ=e^3*w2J c w t x v p := by
    rw [D2HW1j_eval,he,u1,u0,d1]
    change e*((e^2*p-2*(e*v))*t^2-2*w*(e^2*w1J c w t v))=_
    unfold w2J
    linear_combination 2*e^2*v*t^2*hx
  have u2 : U2HW1j.eval σ=e^3*q := by
    rw [U2HW1j_eval,he,ha,d2]
    change A*(e^3*f-e^3*w2J c w t x v p)+a^2*e*t^2*(4-2*(e^2*d))+
      (e*k)^2*(e^2*J/s)=e^3*q
    rw [clean,hJ]
    linear_combination -4*a^2*e*t^2*(1+e*x)*hx
  have d3 : D3HW1j.eval σ=e^4*w3J c w t x d v p q := by
    rw [D3HW1j_eval,he,u2,u1,u0,d2,d1]
    change e*((e^3*q-4*(e^2*p)+(4-2*(e^2*d))*(e*v))*t^2-
      2*w*(e^3*w2J c w t x v p))-2*(e^2*w1J c w t v)^2=_
    unfold w3J
    linear_combination (4*e^3*p-4*e^2*v*(1+e*x))*t^2*hx
  refine ⟨he,u0,u1,u2,?_⟩
  rw [U3HW1j_eval,he,ha,d3]
  change A*(e^4*g-e^4*w3J c w t x d v p q)+
    a^2*e*t^2*(-8+12*(e^2*d)-2*(e^3*f))+(e*k)^2*(e^3*Y/s)=e^4*r
  rw [clean,hY]
  linear_combination a^2*e*t^2*(8*(1+e*x+e^2*x^2)-12*e^2*d)*hx

end QSR.Integration.Ord.AxisField.Lower
