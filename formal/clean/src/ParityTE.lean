import WeakTC
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTE
open FaceZ





open Time0s Time0t EndW0r
variable {w x t : ℂ} {r : Remaining}


open Equal0v SmallAB

variable {F : Type} [Field F] [CharZero F]

theorem parity (φ : ℝ →+* F) {w : F} {A B c : ℝ} (hc : 0<c)
    (sq : w^2= -φ c) (g : φ A=φ B*w) : B=0 := by
  have h : A^2+B^2*c=0 := by
    apply φ.injective
    rw [map_add,map_pow,g,mul_pow,map_mul φ (B^2) c,map_pow,map_zero,sq]
    ring
  have h0 : 0≤B^2*c := mul_nonneg (sq_nonneg _) hc.le
  have h1 : B^2*c=0 := by linarith only [h,h0,sq_nonneg A]
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_right hc.ne')

theorem evenParity (φ : ℝ →+* F) {w : F} (m : Mark Ω B Ψ) (r : Remaining) (ρ E : ℝ)
    (sq : w^2= -φ (m.a*m.b))
    (ev : φ m.b*(φ m.a*φ (r.p₂ 0)-φ m.b*φ (r.p₂ 2)-φ (r.p₂ 1)*w)+
          2*w*(φ ρ*w)+2*φ E*w*(4*(φ ρ*w)-w)=0) : r.p₂ 1=0 := by
  have z : φ (m.b*(m.a*r.p₂ 0-m.b*r.p₂ 2)-(2*ρ+2*E*(4*ρ-1))*(m.a*m.b)) =
      φ (m.b*r.p₂ 1)*w := by
    simp only [map_mul,map_sub,map_add,map_ofNat,map_one]
    rw [map_mul] at sq
    linear_combination ev-(2*φ ρ+2*φ E*(4*φ ρ-1))*sq
  exact (mul_eq_zero.mp (parity φ m.laws.elliptic sq z)).resolve_left
    (right_ne_zero_of_mul m.laws.elliptic.ne')

noncomputable def response {F : Type} [Field F] (a b l p r u y e : F) : F :=
    -48*a^3*b^2*e*l - 96*a^3*b*e^2 - 96*a^3*b*e*p - 96*a^3*b*e + 192*a^2*b^2*e*r + y*(144*a^2*b*e*l*u - 84*a^2*b*e*l + 2304*a^2*e^2*u^2 - 3552*a^2*e^2*u + 1104*a^2*e^2 - 576*a^2*e*p*u + 336*a^2*e*p + 720*a^2*e*u^2 - 2160*a^2*e*u + 672*a^2*e + 288*a*b*e*r*u - 168*a*b*e*r)

omit [CharZero F] in
theorem response_eq (a b l p r u w t : F) :
    corrJ a b l p 0 r w (u*w) 0 t (t*(u*w)) (t*(u*w)^2) =
      response a b l p r u (w^2) (t^2) := by
  unfold corrJ response
  ring

omit [CharZero F] in
theorem residual_eq (a b c d e f u w : F) :
    SmallAB.residual a 0 b c d e f (u*w) w =
      a*u^2*w^2+b*u*w^2+c+e*w^2+(d+f*w^2)*w := by
  unfold SmallAB.residual
  ring

noncomputable def remainder (m : Mark Ω B Ψ) (r : Remaining) (ρ E : ℝ) : ℝ :=
    let y := -(m.a*m.b)
    let p := r.p₂ 0
    let r₂ := r.p₂ 2
    pol0 m.a*ρ^2*y+pol2 m.a m.b m.lam p r₂*ρ*y+
      pol3 m.a m.b m.lam r.K₀ p 0 r₂ (r.m₂ 0) (r.m₂ 2) (r.f₃ 0) (r.f₃ 2)+
      pol5 m.a m.b m.lam r.K₀ p 0 r₂ (r.m₂ 0) (r.m₂ 2) (r.f₃ 0) (r.f₃ 2)*y+
      response m.a m.b m.lam p r₂ ρ y E

end CommonTE
end QSR.Integration.Ord.AxisField.Lower
