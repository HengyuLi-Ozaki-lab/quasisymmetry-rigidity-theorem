import DefsTP
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Labels0au.NormalizeHb
open QSR.Target QSR.LocalJet Third CommonTP
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 70000000
set_option maxRecDepth 70000
variable {E : Type} [_root_.Field E] [CharZero E]

structure Constraint0 (M H L R F2 A0 A2 N J : E) : Prop where
  rowH : -576*A2 + 144*F2 - 18*H + 448*J + 9*L^2 - 36*L*R + 230*L + 36*R^2 - 496*R = 0
  rowG : -10368*A0*M - 10368*A2*M + 1152*H*J - 1440*H*L + 5184*H*M + 8000*J^2 - 6272*J*L + 1215*L^2*M + 1632*L^2 - 4860*L*M*R - 5400*L*M + 4860*M*R^2 + 432*M*R + 1840*M + 576*N = 0
  rowF : -1048*J^2 - 992*J*L - 2673*L*M + 5346*M*R + 7524*M = 0

theorem bridge0 {a b l K0 r m0 m2 n t f2 : E} (na : a ≠ 0)
    (h : polyH0 a b l K0 r m2 f2 t = 0)
    (g : polyG0 a b l K0 r m0 m2 n t = 0)
    (f : polyF0 a b l r t = 0) :
    Constraint0 (a*b^3) (b*K0) (b*l) (b*r/a) (b*f2/a) m0 (b*m2/a) (b^2*n) (b*t) := by
  have inv := mul_inv_cancel₀ na
  refine ⟨?_,?_,?_⟩
  · delta polyH0 at h
    simp only [div_eq_mul_inv]
    linear_combination a⁻¹^2*b * h +
      (18*K0*a*a⁻¹*b + 18*K0*b - 9*a*a⁻¹*b^2*l^2 - 230*a*a⁻¹*b*l - 448*a*a⁻¹*b*t + 36*a⁻¹*b^2*l*r - 144*a⁻¹*b*f2 + 576*a⁻¹*b*m2 + 496*a⁻¹*b*r - 9*b^2*l^2 - 230*b*l - 448*b*t) * inv
  · delta polyG0 at g
    simp only [div_eq_mul_inv]
    linear_combination a⁻¹*b^2 * g +
      (-5184*K0*a*b^4 + 1440*K0*b^2*l - 1152*K0*b^2*t - 1215*a*b^5*l^2 + 5400*a*b^4*l + 10368*a*b^3*m0 - 1840*a*b^3 + 4860*a⁻¹*b^5*r^2 - 1632*b^2*l^2 + 6272*b^2*l*t - 576*b^2*n - 8000*b^2*t^2) * inv
  · delta polyF0 at f
    simp only [div_eq_mul_inv]
    linear_combination b^2 * f +
      (5346*b^4*r) * inv

variable {Ω : Set V} {B : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ} {r : Remaining}

theorem ofGF0 (φ : ℝ →+* E) {e : ℝ} (gf : GF0 m r e) :
    Constraint0 (φ m.a * (φ m.b)^3) (φ m.b * φ r.K₀) (φ m.b * φ m.lam)
      (φ (m.b * r.p₂ 2 / m.a)) (φ m.b * φ (r.f₃ 2) / φ m.a) (φ (r.m₂ 0))
      (φ m.b * φ (r.m₂ 2) / φ m.a) ((φ m.b)^2 * φ r.n₂) (φ m.b * φ e) := by
  delta GF0 at gf
  delta polyH0 polyG0 polyF0 at gf
  have na := (map_ne_zero φ).mpr m.a_ne
  rw [map_div₀,map_mul]
  apply bridge0 na
  · have eq := congrArg φ gf.1
    simp only [map_mul,map_pow,map_sub,map_add,map_neg,map_ofNat,map_zero] at eq
    exact eq
  · have eq := congrArg φ gf.2.1
    simp only [map_mul,map_pow,map_sub,map_add,map_neg,map_ofNat,map_zero] at eq
    exact eq
  · have eq := congrArg φ gf.2.2
    simp only [map_mul,map_pow,map_sub,map_add,map_neg,map_ofNat,map_zero] at eq
    exact eq

end QSR.Integration.Ord.AxisField.Lower.Labels0au.NormalizeHb
