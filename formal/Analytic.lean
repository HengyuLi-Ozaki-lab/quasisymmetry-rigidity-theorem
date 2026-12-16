import AxisData
import QSR.TokamakCircleTheorem

/- Auxiliary, conditional consequence requested in Addendum 13. No use of
the final theorem, a classification of nonround axes, or a smooth front
continuation theorem. -/
open QSR.Target QSR.LocalJet QSR.AxisData

namespace ReviewFinal

theorem analytic_of_axis
    (axis : ∀ (Ω : Set V) (B : QSR.Target.Field) (p ψ : Scalar) (u : QSR.Target.Field),
      Domain Ω → Equilibrium Ω B p → StrongQS Ω B p ψ u →
      AnalyticOnNhd ℝ B Ω → Round Ω ψ) :
    ∀ (Ω : Set V) (B : QSR.Target.Field) (p : Scalar),
      Domain Ω → Equilibrium Ω B p → AnalyticOnNhd ℝ B Ω →
      (∃ ψ u, StrongQS Ω B p ψ u) →
      ∃ χ K, StrongQS Ω B p χ K ∧ Killing Ω K := by
  rintro Ω B p hΩ hE ha ⟨ψ,u,hq⟩
  obtain ⟨a,o,r,an,rp,circle⟩ := axis Ω B p ψ u hΩ hE hq ha
  obtain ⟨c,_,_,qs,hk⟩ :=
    analytic_strongQS_circle_killing_output hΩ hE hq an rp circle ha
  exact ⟨_,_,qs,hk⟩

end ReviewFinal

#check @QSR.Target.analytic_strongQS_circle_killing_output
#check @ReviewFinal.analytic_of_axis
#print axioms QSR.Target.analytic_strongQS_circle_killing_output
#print axioms ReviewFinal.analytic_of_axis
