import QSR.Target

/-! Interior consequences specialized to the actual target's hypotheses. -/
namespace QSR.Target

open QSR.LocalJet Matrix Set Filter
open scoped Topology ContDiff

theorem smoothAt_of_near {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set V} {f : V → F} {x : V} (h : SmoothNear s f) (hx : x ∈ s) :
    ContDiffAt ℝ ∞ f x := by
  obtain ⟨U, ho, hi, hf⟩ := h
  exact (hf x (hi hx)).contDiffAt (ho.mem_nhds (hi hx))

/-- All six interior identities, directly from the conjecture's definitions. -/
theorem interior_identities {Ω : Set V} {B u : Field} {p ψ : Scalar} {x : V}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hQ : StrongQS Ω B p ψ u) (hx : x ∈ Ω) :
    fderiv ℝ ψ x (u x) = 0 ∧ fderiv ℝ B x (u x) - fderiv ℝ u x (B x) = 0 ∧
    fderiv ℝ (fun y => B y ⬝ᵥ B y) x (u x) = 0 ∧ (strain (fieldJet u x)) *ᵥ B x = 0 ∧
    (strain (fieldJet u x)).trace = 0 ∧ (strain (fieldJet u x)).det = 0 := by
  have hcl := subset_closure hx
  apply strong_qs_field (ψ := ψ) (B := B) (U := u)
  · exact (smoothAt_of_near hE.smoothB hcl).differentiableAt (by simp)
  · exact (smoothAt_of_near hQ.smoothU hcl).differentiableAt (by simp)
  · exact (smoothAt_of_near hQ.flux.smoothFlux hcl).of_le
      (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  · exact hE.nonzero x hcl
  · exact hE.divZero x hx
  · exact hQ.divZero x hx
  · filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy using hQ.crossEq y hy
  · have he : (fun y => B y ⬝ᵥ u y) = (fun y => u y ⬝ᵥ B y) := funext fun y =>
      dotProduct_comm _ _
    rw [he]
    exact hQ.covectorEq x hx

#print axioms interior_identities
#check @interior_identities

end QSR.Target
