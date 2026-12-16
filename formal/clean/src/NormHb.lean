import Exit0ax
import DefsTP
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Labels0au.NormalizeHb
open QSR.Target QSR.LocalJet Third Series0ax Taylor0av CommonTP
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 70000000
set_option maxRecDepth 70000
variable {E : Type} [_root_.Field E] [CharZero E]

structure Scaled (M U X T H L f0 f2 m0 m2 N : E) : Prop where
  hf2 : f2=H/8+X^2/18-5*X/36+X*T/4-76/9+L/8-5*T/2+4*m2
  hf0 : f0= -5*H/24+X^2/24+X/3+X*T/6+8*m0/3-13/3-L/24-3*T/2+2*m2/3
  hm0 : m0=H/2-7*X^2/384-11*X/96-5*X*T/32+275/96-L/2+15*T/8-m2
  hn : 2*N= -4*H*T+5*H*L-120*U+8*T^2-12*T*L-3*L^2+
    6*T*(X-12)*M+(3*X^2-46*X+84)*M

theorem scale {a b l k X f0 f2 m0 m2 n w h t : E} (na : a ≠ 0) (nb : b ≠ 0)
    (s : Strong a b l k X f0 f2 m0 m2 n w h t) :
    Scaled (a*b^3) (b^2*h) X (b*t) (b*k) (b*l) f0 (b*f2/a) m0 (b*m2/a) (b^2*n) := by
  have sq : w^2= -(a*b)/2 := by linear_combination s.sq/2
  have ai := mul_inv_cancel₀ na
  have bi := mul_inv_cancel₀ nb
  refine ⟨?_,?_,?_,?_⟩
  · rw [s.hf2,sq]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,← inv_pow]
    linear_combination (b*(k/8+X*t/4+l/8-5*t/2) + (a*a⁻¹+1)*(X^2/18-5*X/36-76/9))*ai +
      (a*a⁻¹)^2*(X^2/18-5*X/36-76/9)*bi
  · rw [s.hf0,sq]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,← inv_pow]
    linear_combination (-5*b*k/24+X*b*t/6-b*l/24-3*b*t/2+2*b*m2*a⁻¹/3)*ai
  · rw [s.hm0,sq]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,← inv_pow]
    linear_combination (b*k/2-5*X*b*t/32-b*l/2+15*b*t/8-b*m2*a⁻¹)*ai
  · have hh := s.hn
    rw [show w^4=(w^2)^2 by ring,sq] at hh
    apply mul_left_cancel₀ na
    linear_combination b^2 * hh

noncomputable def slope (X H L R f0 f2 m0 m2 : E) : E :=
  -16*H+12*R^2-12*L*R-6*(X+8)*R+3*L^2+(3*X+16)*L-48*f0+
    128*m0+3*X^2/2+16*X-40+48*f2-160*m2

variable {Ω : Set V} {B : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ} {r : Remaining}

theorem transfer (φ : ℝ →+* E) (pr : EndW0r.profile m r) :
    φ (m.b * r.p₂ 2 / m.a) = (φ (Bound0y.tag m r) - 11)/3 + φ m.b * φ m.lam/2 ∧
    slope (φ (Bound0y.tag m r)) (φ m.b * φ r.K₀) (φ m.b * φ m.lam)
      (φ (m.b * r.p₂ 2 / m.a)) (φ (r.f₃ 0)) (φ m.b * φ (r.f₃ 2) / φ m.a)
      (φ (r.m₂ 0)) (φ m.b * φ (r.m₂ 2) / φ m.a) = φ (CommonTD.H2 m r) := by
  constructor
  · have c : m.b * r.p₂ 2 / m.a = (Bound0y.tag m r - 11)/3 + m.b*m.lam/2 := by
      unfold Bound0y.tag
      linear_combination pr.2.2
    rw [c,map_add,map_div₀,map_div₀,map_mul,map_sub,map_ofNat,map_ofNat,map_ofNat]
  · unfold slope CommonTD.H2
    rw [pr.1]
    simp only [map_add,map_sub,map_div₀,map_mul,map_neg,map_pow,map_ofNat,map_zero,zero_pow,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,zero_div]
    ring

end QSR.Integration.Ord.AxisField.Lower.Labels0au.NormalizeHb
