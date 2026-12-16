import Assembly82
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

/-- A scale for three rates, selected without changing field or valuation. -/
theorem peak83 {F : Type} [Field F] {R : ValuationSubring F}
    {ε η u v : F} (ne : ε ≠ 0) (s : Reduces R ε 0)
    (tiny : Reduces R (η/ε) 0) (du : Reduces R (η*u) 0) (dv : Reduces R (η*v) 0) :
    ∃ τ : F, τ ≠ 0 ∧ Reduces R τ 0 ∧ Reduces R (η/τ) 0 ∧
      τ/ε ∈ R ∧ τ*u ∈ R ∧ τ*v ∈ R ∧ (τ/ε=1 ∨ τ*u=1 ∨ τ*v=1) := by
  let c : Fin 10 → F := ![u,v,ε⁻¹,ε⁻¹,ε⁻¹,ε⁻¹,ε⁻¹,ε⁻¹,ε⁻¹,ε⁻¹]
  obtain ⟨j,nj,h⟩ := largest66 R c (inv_ne_zero ne) Finset.univ
  let τ := (c j)⁻¹
  have h1 : τ * c j = 1 := inv_mul_cancel₀ nj
  have m (i) : τ * c i ∈ R := by
    unfold τ
    rw [mul_comm,← div_eq_mul_inv]
    exact h i (Finset.mem_univ i)
  have a : τ / ε ∈ R := by rw [div_eq_mul_inv];exact m 9
  have sm := (Reduces.self (⟨τ/ε,a⟩ : R)).mul s
  change Reduces R (τ / ε * ε) _ at sm
  rw [div_mul_cancel₀ _ ne,mul_zero] at sm
  have cj : c j = u ∨ c j = v ∨ c j = ε⁻¹ := by fin_cases j <;> simp [c]
  refine ⟨τ,inv_ne_zero nj,sm,?_,a,m 0,m 1,?_⟩
  · unfold τ
    rw [div_inv_eq_mul]
    rcases cj with e|e|e
    · rwa [e]
    · rwa [e]
    · rwa [e,← div_eq_mul_inv]
  · rcases cj with e|e|e
    · exact .inr (.inl (by rwa [e] at h1))
    · exact .inr (.inr (by rwa [e] at h1))
    · exact .inl (by rw [div_eq_mul_inv];rwa [e] at h1)

end QSR.Integration.Ord.AxisField.Lower
