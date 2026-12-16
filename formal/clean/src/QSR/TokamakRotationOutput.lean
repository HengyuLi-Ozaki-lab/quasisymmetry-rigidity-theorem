import QSR.DenseRank

/-! For analytic magnetic fields, an interior commuting physical rotation
provides the prescribed generator and an explicit flux on the original closure. -/
noncomputable section
namespace QSR.Target

open QSR.LocalJet QSR.FluxTransport QSR.VacuumRank Matrix Set
open scoped ContDiff

/-- No invariance of the domain, boundary, or input flux under the rotation
is required. The pressure and the original QS witnesses need only be smooth. -/
theorem analytic_commuting_rotation_scaled_output {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (analytic : AnalyticOnNhd ℝ B Ω) {a o : V} (ha : a ≠ 0)
    (comm : ∀ x ∈ Ω, fderiv ℝ B x (QSR.Rotation.K a o x) = a ×₃ B x) :
    ∃ c : ℝ, c ≠ 0 ∧ (∀ x ∈ closure Ω, QSR.Rotation.K a o x = c • u x) ∧
      StrongQS Ω B p (fun x => c * ψ x) (QSR.Rotation.K a o) ∧ Killing Ω (QSR.Rotation.K a o) := by
  let K := QSR.Rotation.K a o
  have sm : ContDiff ℝ ∞ K := (crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)
  have near : SmoothNear (closure Ω) K := ⟨univ,isOpen_univ,subset_univ _,sm.contDiffOn⟩
  have dK (x : V) : fderiv ℝ K x = crossCLM a :=
    ((crossCLM a).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const o)).fderiv
  have kill : Killing Ω K := by
    intro y _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [strain,fieldJet,dK,crossCLM,cross_apply,basisVec]
  obtain ⟨γ,curve,hin,_,_⟩ := hq.flux.axis
  obtain ⟨t,nonfixed⟩ := QSR.Rotation.exists_nonfixed_on_axis (o := o) curve ha
  obtain ⟨⟨c,hc,eqn⟩,_⟩ := dense_rank_commuting_killing ho he hq
    (analytic_rank_dense ho he hq analytic) near kill ⟨γ t,hin (mem_range_self t),nonfixed⟩
    (fun x hx => by rw [dK]; exact comm x hx)
  exact ⟨c,hc,eqn,strongQS_scale_on_closure ho he hq hc near eqn,kill⟩

#print axioms analytic_commuting_rotation_scaled_output
end QSR.Target
