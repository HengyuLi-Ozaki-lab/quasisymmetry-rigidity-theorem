import BodyOps

/-! Covariant weights for all scalar data. The same quartic density enters
both numerator and denominator. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Projection.Gauged

def dividedForm {n : ℕ} (ρ : ℝ) (q : Fin (n+1) → ℝ) :=
  fun i : Fin (n+1) => q i / ρ^i.val

namespace AtPoint
variable (p : AtPoint)
def δ := p.σ * p.f

theorem sig_ne : p.σ ≠ 0 := by
  intro e
  have h := p.hs
  simp [e] at h

theorem delta_ne : p.δ ≠ 0 := mul_ne_zero p.sig_ne p.hf.ne'
theorem delta_rho : p.δ = p.ρ/p.f := by
  have f := p.hf.ne'
  unfold δ ρ
  field_simp
  ring

theorem div_sq : p.δ^2 = p.f^2 := by rw [δ,mul_pow,p.hs,one_mul]

theorem weight_term (a : ℝ) (n i : ℕ) (z : ℝ) :
    p.weight a (term n i z) = term n i (a*p.ρ^i*z) := by
  funext k j
  unfold weight term
  split
  · next h => rw [h.2]
  · exact mul_zero _

theorem weight_form (n : ℕ) (q : Fin (n+1) → ℝ) :
    p.weight 1 (form n (dividedForm p.ρ q)) = form n q := by
  have hn := mul_ne_zero p.sig_ne (pow_ne_zero 2 p.hf.ne')
  funext k j
  simp only [weight,form,one_mul]
  split
  · split
    · exact mul_div_cancel₀ _ (pow_ne_zero _ hn)
    · exact mul_zero _
  · exact mul_zero _

theorem weight_const (a b u v : ℝ) (H : Form) (h : a*u = b*v) :
    p.weight a (fun n j => u*H n j) = fun n j => v*p.weight b H n j := by
  funext n j
  unfold weight
  linear_combination (p.ρ^j * H n j) * h

theorem weight_neg (a : ℝ) (F : Form) : p.weight a (-F) = -p.weight a F := by
  funext n j
  simp [weight]
end AtPoint

variable {ι ι' : Type*}
structure Scaled (p : AtPoint) (q : Params ℝ ι) (w : Params ℝ ι') : Prop where
  ruleA : q.a/p.f = -p.c*p.ρ
  ruleB : q.b*p.ρ/p.f = -1/p.c
  flux : p.weight p.δ⁻¹ (ψ w) = ψ q
  lam : p.δ*w.lam = q.lam
  key : p.δ*w.K₀ = q.K₀
  current2 : p.δ^2*w.C₂ = q.C₂
  coeff2 : p.δ^2*w.n₂ = q.n₂
  p2 : w.p₂ = dividedForm p.ρ q.p₂
  m2 : w.m₂ = dividedForm p.ρ q.m₂
  m3 : w.m₃ = dividedForm p.ρ q.m₃
  f3 : w.f₃ = dividedForm p.ρ q.f₃
  f4 : w.f₄ = dividedForm p.ρ q.f₄

namespace Scaled
variable {p : AtPoint} {q : Params ℝ ι} {w : Params ℝ ι'} (z : Scaled p q w)
include z

theorem linear : p.δ*c₁ w = c₁ q := by
  unfold c₁
  rw [← z.lam,← z.key]
  ring

theorem density_eq : p.weight 1 (density w) = density q := by
  unfold density
  rw [p.weight_add,p.weight_add,p.weight_sub,p.weight_term,p.weight_term,
    z.m2,z.m3,p.weight_form,p.weight_form]
  norm_num

theorem current_eq : p.weight 1 (current w) = current q := by
  have h := p.weight_const 1 p.δ⁻¹ (c₁ w) (c₁ q) (ψ w)
    (by rw [← z.linear,← mul_assoc, inv_mul_cancel₀ p.delta_ne])
  unfold current
  rw [p.weight_add,p.weight_add,p.weight_add,p.weight_add,p.weight_add,
    z.density_eq,p.weight_term,z.p2,z.f3,z.f4,p.weight_form,p.weight_form,p.weight_form,
    h,z.flux]
  norm_num

theorem mass_eq (l : Fin 5 → ℝ) :
    p.weight 1 (mass w (dividedForm p.ρ l)) = mass q l := by
  unfold mass
  rw [p.weight_add,z.density_eq,p.weight_form]

theorem flux_eq (l : Fin 5 → ℝ) :
    p.weight 1 (fluxI w (dividedForm p.ρ l)) = fluxI q l := by
  unfold fluxI
  rw [p.weight_add,z.current_eq,p.weight_form]

theorem pair_eq : p.weight 1 (strengthPair w) = strengthPair q := by
  have d := p.delta_ne
  have h := p.weight_const 1 p.δ⁻¹ (c₁ w) (c₁ q) (ψ w)
    (by rw [← z.linear,← mul_assoc, inv_mul_cancel₀ d])
  have h₂ := p.weight_const 1 (p.δ⁻¹*p.δ⁻¹) w.C₂ q.C₂
    (conv (· * ·) (ψ w) (ψ w)) (by rw [← z.current2]; field_simp; ring)
  unfold strengthPair
  rw [p.weight_add,p.weight_add,p.weight_term,h,h₂,← p.conv_weight,z.flux]
  norm_num

theorem curl_eq : p.weight p.δ (curlTarget w) = curlTarget q := by
  have d := p.delta_ne
  have h₁ := p.weight_const p.δ p.δ⁻¹ (w.n₂-c₁ w^2-2*w.C₂)
    (q.n₂-c₁ q^2-2*q.C₂) (ψ w) (by
      rw [← z.coeff2,← z.linear,← z.current2]
      field_simp
      ring)
  have h₂ := p.weight_const p.δ p.δ⁻¹ (2*w.C₂) (2*q.C₂) (ψ w)
    (by rw [← z.current2]; field_simp; ring)
  have h₃ : p.δ*(-w.lam-c₁ w) = -q.lam-c₁ q := by
    rw [mul_sub,mul_neg,z.lam,z.linear]
  dsimp only [curlTarget]
  rw [p.weight_neg,p.weight_add,← one_mul p.δ,← p.conv_weight,← p.conv_weight,
    z.density_eq,z.current_eq,p.weight_add,p.weight_add,p.weight_term,p.weight_term,
    pow_zero,mul_one,z.linear,h₃,h₁,h₂,z.flux]

theorem gauge_eq : p.weight (1/p.f) (radialTarget w) = radialTarget q := by
  funext n j
  unfold AtPoint.weight radialTarget
  split
  · next h =>
      rw [h.2,pow_one,← z.key,p.delta_rho]
      ring
  · split
    · next h =>
      have e := congrFun (congrFun z.curl_eq 2) (j-1)
      rw [← e,AtPoint.weight,p.delta_rho]
      have he : p.ρ^j = p.ρ^(j-1)*p.ρ := by
        rw [← pow_succ,Nat.sub_add_cancel h.2.1]
      rw [he]
      ring
    · exact mul_zero _

end Scaled
end QSR.Integration.Ord.Lead.Perm.Body
