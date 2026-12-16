import BodyWeights
import BodyTensor

/-! Transport of the marked parameters. The quadratic pressure constants
use the very same orientation as the first residual. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Target QSR.LocalJet QSR.Projection.Gauged

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

def normalized (m : Mark Ω B Ψ) (r : Remaining) : Params ℝ ℝ :=
  let ρ := Pivot.orient m * Pivot.f m ^ 2
  ⟨fun s => Pivot.k m (s/Pivot.f m)/Pivot.f m,
    fun s => -Pivot.Y m s/(Pivot.c m*Pivot.X m s), Pivot.torsion m, deriv,
    -Pivot.c m,-1/Pivot.c m,2*Pivot.t₀ m,Khat m r,
    r.C₂/Pivot.f m ^ 2,r.n₂/Pivot.f m ^ 2,
    dividedForm ρ r.p₂,dividedForm ρ r.m₂,dividedForm ρ r.f₃,
    dividedForm ρ r.m₃,dividedForm ρ r.f₄⟩

theorem normalized_p₂ (m : Mark Ω B Ψ) (r : Remaining) :
    (normalized m r).p₂ 0 = p0hat m r ∧
    (normalized m r).p₂ 1 = p1hat m r ∧
    (normalized m r).p₂ 2 = p2hat m r := by
  have hs := (Pivot.scale_data m).1
  refine ⟨?_,?_,?_⟩
  · change r.p₂ 0 / (_ ^ (0:ℕ)) = r.p₂ 0
    rw [pow_zero,div_one]
  · change r.p₂ 1 / ((Pivot.orient m * Pivot.f m ^ 2) ^ (1:ℕ)) =
      Pivot.orient m * r.p₂ 1 / Pivot.f m ^ 2
    rcases sq_eq_one_iff.mp hs with h | h <;> simp [h,div_neg,neg_div]
  · change r.p₂ 2 / ((Pivot.orient m * Pivot.f m ^ 2) ^ (2:ℕ)) =
      r.p₂ 2 / Pivot.f m ^ 4
    rw [mul_pow,hs,one_mul,← pow_mul]

theorem normalized_flux (h : Ready u m) (pin : Pivot.PinneyCase m) (r : Remaining) (s : ℝ)
    (ha : m.a/(atTime h pin s).f = -(atTime h pin s).c*(atTime h pin s).ρ)
    (hb : m.b*(atTime h pin s).ρ/(atTime h pin s).f = -1/(atTime h pin s).c) :
    (atTime h pin s).weight (atTime h pin s).δ⁻¹ (ψ (normalized m r)) =
      ψ (m.params r) := by
  let p := atTime h pin s
  have hf := p.hf.ne'
  have hr := p.ρ_ne
  have a : p.δ⁻¹ * p.ρ^2 * (-p.c/2) = m.a/2 := by
    have H : m.a = -p.c*p.ρ*p.f := (div_eq_iff hf).mp ha
    rw [H,p.delta_rho]
    field_simp
    ring
  have b : p.δ⁻¹ * p.ρ^0 * ((-1/p.c)/2) = m.b/2 := by
    have H : m.b*p.ρ/p.f = -1/p.c := hb
    rw [← H,p.delta_rho]
    field_simp
    ring
  unfold ψ
  rw [p.weight_add,p.weight_term,p.weight_term]
  exact congrArg₂ (fun l v : ℝ => term 2 0 l + term 2 2 v) b a

theorem scaled (h : Ready u m) (pin : Pivot.PinneyCase m) (r : Remaining) (s : ℝ) :
    Scaled (atTime h pin s) (m.params r) (normalized m r) := by
  let p := atTime h pin s
  have hf := p.hf.ne'
  have A : p.σ*m.a/p.f^3 = -p.c := (Pivot.scale_data m).2.1
  have B' : p.σ*m.b*p.f = -1/p.c := (Pivot.scale_data m).2.2.1
  have a : m.a/p.f = -p.c*p.ρ := by
    rw [← A,AtPoint.ρ]
    rcases sq_eq_one_iff.mp p.hs with z | z <;> rw [z] <;> field_simp <;> ring
  have b : m.b*p.ρ/p.f = -1/p.c := by
    rw [← B',AtPoint.ρ]
    field_simp
    ring
  refine ⟨a,b,normalized_flux h pin r s a b,?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl⟩
  · change p.σ*p.f*(2*(p.σ*m.lam/(2*p.f))) = m.lam
    rcases sq_eq_one_iff.mp p.hs with z | z <;> rw [z] <;> field_simp <;> ring
  · change p.σ*p.f*(p.σ*r.K₀/p.f) = r.K₀
    rcases sq_eq_one_iff.mp p.hs with z | z <;> rw [z] <;> field_simp
  · exact p.div_sq.symm ▸ (mul_div_cancel₀ r.C₂ (pow_ne_zero 2 hf))
  · exact p.div_sq.symm ▸ (mul_div_cancel₀ r.n₂ (pow_ne_zero 2 hf))

end QSR.Integration.Ord.Lead.Perm.Body
