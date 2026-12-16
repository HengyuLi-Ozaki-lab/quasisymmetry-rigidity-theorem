import FiveProfileAlgebra

/-! The third scalar profile scales with the signed cube of the length
factor. In particular reversing the second label changes its sign. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Projection.Gauged QSR.Projection.Gauged.Taylor

variable {ι ι' : Type*} {p : AtPoint} {q : Params ℝ ι} {w : Params ℝ ι'}

set_option maxHeartbeats 700000 in
theorem Scaled.target_four (z : Scaled p q w) (l : Fin 5 → ℝ) (n : ℝ) (j : ℕ) :
    p.δ * p.ρ^j * target4 w (dividedForm p.ρ l) (n/p.δ^3) j = target4 q l n j := by
  have hf : p.weight 1 (form 4 w.f₄) = form 4 q.f₄ := by rw [z.f4,p.weight_form]
  have hm : p.weight 1 (form 2 w.m₂) = form 2 q.m₂ := by rw [z.m2,p.weight_form]
  have hp : p.weight 1 (form 2 w.p₂) = form 2 q.p₂ := by rw [z.p2,p.weight_form]
  have hd := p.delta_ne
  unfold target4
  rw [← z.lam,← z.linear,← z.coeff2,← z.current2,← p.weight_form 4 l,← hf,← hm,← hp,
    ← z.flux,p.conv_weight,p.conv_weight,p.conv_weight]
  simp only [AtPoint.weight]
  field_simp
  ring

end QSR.Integration.Ord.Lead.Perm.Body
