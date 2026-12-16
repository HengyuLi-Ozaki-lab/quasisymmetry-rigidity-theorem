import Assembly98
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 10500000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

set_option maxHeartbeats 41000000

theorem scale99 {a d e z u γ z₃ u₃ l : ResidueField O}
    [CharZero (ResidueField O)] (nd : d ≠ 0)
    (da : Pair74 h O η 1 a 0)
    (rd : Pair74 h O η 1 d (z+l*d-d^2))
    (re : Pair74 h O η 1 e (u+l*e-e^2))
    (rz : Pair74 h O η 1 z (z₃+2*l*z-d*z))
    (ru : Pair74 h O η 1 u (u₃+2*l*u-e*u))
    (rg : Pair74 h O η 1 γ ((l-e)*γ))
    (sys : System98 a d e z u γ z₃ u₃) :
    let t := e/d
    let v := z/d^2
    let U := u/d^2
    let G := a*γ/(2*d)
    let V₃ := z₃/d^3
    let U₃ := u₃/d^3
    Pair74 h O η 1 t (d*(U-t^2-(v-1)*t)) ∧
    Pair74 h O η 1 v (d*(V₃-(1+2*(v-1))*v)) ∧
    Pair74 h O η 1 U (d*(U₃-(t+2*(v-1))*U)) ∧
    Pair74 h O η 1 G (d*(-(v-1+t)*G)) ∧
    v+2*t+U+G=0 ∧ V₃-U₃+v*t-U+G*v=0 ∧ U₃+V₃*t+2*v*U=0 := by
  intro t v U G V₃ U₃
  have dd : Pair74 h O η 1 (d^2) (2*d*(z+l*d-d^2)) := by
    convert rd.times rd using 1 <;> ring
  have db : Pair74 h O η 1 (2*d) (2*(z+l*d-d^2)) := by
    simpa only [Nat.cast_ofNat] using rd.num 2
  have c : d^8*(d⁻¹)^8=1 := by rw [← mul_pow,mul_inv_cancel₀ nd,one_pow]
  obtain ⟨p,q,r⟩ := sys
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · convert divPair79 re rd nd using 1
    unfold U v t
    field_simp
    ring
  · convert divPair79 rz dd (pow_ne_zero _ nd) using 1
    unfold V₃ v
    field_simp
    ring
  · convert divPair79 ru dd (pow_ne_zero _ nd) using 1
    unfold U₃ v t U
    field_simp
    linear_combination (-2*d*z*u+d^2*u₃-d^2*e*u+2*d^3*u)*c
  · convert divPair79 (da.times rg) db (mul_ne_zero two_ne_zero nd) using 1
    unfold G v t
    field_simp
    ring
  · unfold v t U G
    field_simp
    linear_combination d^4*p
  · unfold V₃ U₃ v t U G
    field_simp
    linear_combination q + (2*z₃-2*u₃+2*z*e-2*d*u)*c
  · unfold U₃ V₃ t v U
    field_simp
    linear_combination d^7*r

end QSR.Integration.Ord.AxisField.Lower
