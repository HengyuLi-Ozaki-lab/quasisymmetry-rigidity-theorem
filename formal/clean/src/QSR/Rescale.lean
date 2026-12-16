import QSR.Local
import Mathlib.Analysis.Calculus.MeanValue

/-! The multiplicative freedom of strong generators on a connected domain.
The dense-set hypothesis is explicit: the smooth torus example in the research
notes shows that it can fail on an open annulus. -/
noncomputable section
namespace QSR.Rescale

open QSR.LocalJet Matrix Set

def residual (B u : V → V) (x : V) : V :=
  curl (fieldJet B x) ×₃ u x + grad (fun y => u y ⬝ᵥ B y) x

theorem residual_smul (B u : V → V) (f : V → ℝ) (x : V)
    (hf : DifferentiableAt ℝ f x) (hC : DifferentiableAt ℝ (fun y => u y ⬝ᵥ B y) x) :
    residual B (fun y => f y • u y) x =
      f x • residual B u x + (u x ⬝ᵥ B x) • grad f x := by
  have prodgrad : grad (fun y => (f y • u y) ⬝ᵥ B y) x =
      f x • grad (fun y => u y ⬝ᵥ B y) x + (u x ⬝ᵥ B x) • grad f x := by
    simp only [smul_dotProduct, smul_eq_mul]
    funext i
    change fderiv ℝ (fun y => f y * (u y ⬝ᵥ B y)) x (basisVec i) = _
    rw [fderiv_mul hf hC]
    rfl
  simp only [residual, map_smul, prodgrad, smul_add, add_assoc]

/-- On any connected open set, two proportional strong generators with
nonzero u·B densely have a constant ratio. Only their Q3 equations are used. -/
theorem factor_constant_of_dense (Ω : Set V) (B u : V → V) (f : V → ℝ)
    (ho : IsOpen Ω) (hc : IsPreconnected Ω) (hf : ContDiffOn ℝ 1 f Ω)
    (hC : DifferentiableOn ℝ (fun y => u y ⬝ᵥ B y) Ω)
    (hD : Ω ⊆ closure {x ∈ Ω | u x ⬝ᵥ B x ≠ 0})
    (h1 : ∀ x ∈ Ω, residual B u x = 0)
    (h2 : ∀ x ∈ Ω, residual B (fun y => f y • u y) x = 0) :
    ∀ x ∈ Ω, ∀ z ∈ Ω, f x = f z := by
  have hfd := hf.differentiableOn (by norm_num)
  have he : EqOn (fderiv ℝ f) 0 {x ∈ Ω | u x ⬝ᵥ B x ≠ 0} := by
    intro x hx
    have e := residual_smul B u f x (hfd.differentiableAt (ho.mem_nhds hx.1))
      (hC.differentiableAt (ho.mem_nhds hx.1))
    rw [h1 x hx.1, h2 x hx.1, smul_zero, zero_add] at e
    have hz : grad f x = 0 := (smul_eq_zero.mp e.symm).resolve_left hx.2
    apply ContinuousLinearMap.ext
    intro v
    rw [← eval_grad, hz, dotProduct_zero]
    rfl
  have hdf : ContinuousOn (fderiv ℝ f) Ω :=
    (hf.continuousOn_fderiv_of_isOpen ho (by norm_num))
  have hall := he.of_subset_closure hdf continuousOn_const (fun _ h => h.1) hD
  exact fun _ hx _ hz => ho.is_const_of_fderiv_eq_zero hc hfd hall hx hz

#print axioms residual_smul
#print axioms factor_constant_of_dense

end QSR.Rescale
