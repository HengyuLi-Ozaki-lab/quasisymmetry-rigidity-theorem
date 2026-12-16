import FinalW0l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1900000000
set_option maxRecDepth 300000
attribute [local instance] czW1f


theorem jetBridgeW0m {L : Type} [Field L] (a c w x d f g v p q r k t e C z z1 z2 z3 : L)
    (ne : e≠0) (nk : k≠0) (kt : k*t=1)
    (h0 : z=v-C*(x-w)-a^2*t^2)
    (h1 : z1=p-C*(d-w1J c w t v)+2*a^2*x*t^2)
    (h2 : z2=q-C*(f-w2J c w t x v p)-a^2*(4*x^2-2*d)*t^2)
    (h3 : z3=r-C*(g-w3J c w t x d v p q)-a^2*(-8*x^3+12*x*d-2*f)*t^2) :
    let I := e*k
    let s := e*k^2
    let B := e*w
    let X := e*x
    let E := e^2*d
    let F := e^3*f
    let G := e^4*g
    let Z := e*v
    let M := e^2*p
    let J := e^3*q
    let N := e^4*r
    let c1 := t^3*Z-I*(c*t^2)
    let c2 := t^3*(M-2*X*Z)-2*B*c1
    let c3 := t^3*(J-4*X*M+(4*X^2-2*E)*Z)+4*B^2*c1-2*I*c1^2-2*B*c2
    Z=C*(X-B)+I*(I*(z/s)+t^3*a^2) ∧
    M=C*(E+B^2)+I*(I*(e*z1/s)-C*c1-2*a^2*X*t^3) ∧
    J=C*(F-2*B^3)+I*(I*(e^2*z2/s)-C*c2+a^2*(4*X^2-2*E)*t^3) ∧
    N=C*(G+6*B^4)+I*(I*(e^3*z3/s)-C*c3+a^2*(-8*X^3+12*X*E-2*F)*t^3) := by
  intro I s B X E F G Z M J N c1 c2 c3
  have div (y : L) : I*(I*(y/s))=e*y := by unfold I s;field_simp;ring
  have tx : I*t^3=e*t^2 := by unfold I;linear_combination e*t^2*kt
  have iu : I^2*t^2=e^2 := by unfold I;linear_combination e^2*(k*t+1)*kt
  have u1 : I*c1=e^2*w1J c w t v+B^2 := by
    unfold c1 Z w1J B
    linear_combination (e*v)*tx-c*iu
  have u2 : I*c2=e^3*w2J c w t x v p-2*B^3 := by
    unfold c2 M X Z w2J B
    unfold B at u1
    linear_combination (e^2*p-2*(e*x)*(e*v))*tx-2*e*w*u1
  have u3 : I*c3=e^4*w3J c w t x d v p q+6*B^4 := by
    unfold c3 J X M E Z w3J B
    unfold B at u1 u2
    linear_combination (e^3*q-4*e*x*(e^2*p)+(4*(e*x)^2-2*e^2*d)*(e*v))*tx +
      (4*(e*w)^2-2*(I*c1+e^2*w1J c w t v+(e*w)^2))*u1-2*e*w*u2
  constructor
  · rw [mul_add,div]
    unfold Z X B
    linear_combination -e*h0-a^2*tx
  refine ⟨?_,?_,?_⟩
  · rw [mul_sub I, mul_sub I,div]
    unfold M E B X
    unfold B at u1
    linear_combination -e^2*h1+C*u1+2*a^2*e*x*tx
  · rw [mul_add I, mul_sub I,div]
    unfold J F B X E
    unfold B at u2
    linear_combination -e^3*h2+C*u2-a^2*(4*(e*x)^2-2*e^2*d)*tx
  · rw [mul_add I, mul_sub I,div]
    unfold N G B X E F
    unfold B at u3
    linear_combination -e^4*h3+C*u3-a^2*(-8*(e*x)^3+12*(e*x)*(e^2*d)-2*(e^3*f))*tx

end QSR.Integration.Ord.AxisField.Lower
