import EvalHW1j
import RecoverHW1j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f

theorem measureHW1j (ii w a c l p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16
    k t e x d f g v p q r A L M J Y : K)
    (nk : k≠0) (ne : e≠0) (unit : k*t=1) (hx : e*x=1) (hc : 2*a*ii=A)
    (hL : L=v-A*(x-w)-a^2*t^2)
    (hM : M=p-A*(d-w1J c w t v)+2*a^2*x*t^2)
    (hJ : J=q-A*(f-w2J c w t x v p)-a^2*(4*x^2-2*d)*t^2)
    (hY : Y=r-A*(g-w3J c w t x d v p q)-a^2*(-8*x^3+12*x*d-2*f)*t^2)
    (zero : directHW1j a c l w p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16
        k t x d f g v p q r = 0) :
    let s := e*k^2
    let σ := slotsHW1j ii w a c l p5 p6 p7 p8 (e*k) (e^2*d) (e^3*f) (e^4*g)
      t p9 p10 p11 p12 p13 p14 p15 p16 (L/s) (e*M/s) (e^2*J/s) (e^3*Y/s)
    polyHW1j.eval σ = 0 := by
  intro s σ
  obtain ⟨he,u0,u1,u2,u3⟩ := recoverHW1j ii w a c l p5 p6 p7 p8 p9 p10 p11 p12 p13
    p14 p15 p16 k t e x d f g v p q r A L M J Y nk ne unit hx hc hL hM hJ hY
  have value := scaleHW1j a c l w p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16
    k t x d f g v p q r e
  rw [zero,mul_zero,hx] at value
  rw [polyHW1j_eval,he,u0,u1,u2,u3]
  exact value.symm

end QSR.Integration.Ord.AxisField.Lower
