import Speed14
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! The autonomous obstruction also excludes a rational differential
parameter on any open arc if the parameter itself stays real, finite
and single valued on the closed orbit. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open Polynomial Set Filter QSR.Target QSR.LocalJet
open scoped Topology
attribute [local instance] axisModule

variable {f : ℝ → ℝ} {d : ℝ}

theorem relation_at (hf : ∀ s, AnalyticAt ℝ f s) (P Q : ℂ[X]) (s : ℝ) :
    value s (aeval (lift f hf) Q * D (lift f hf)) = value s (aeval (lift f hf) P) ↔
    Q.eval (f s : ℂ) * ↑(deriv f s) = P.eval (f s : ℂ) := by
  rw [map_mul,← aeval_algHom_apply,← aeval_algHom_apply,deriv_lift]
  rfl

theorem relation_on_arc (hf : ∀ s, AnalyticAt ℝ f s) (hp : Function.Periodic f d) (hd : 0 < d)
    (free : FreeArc f) (P Q : ℂ[X]) {s : ℝ}
    (eq : ∀ᶠ x in 𝓝 s, Q.eval (f x : ℂ) * ↑(deriv f x) = P.eval (f x : ℂ)) :
    P = 0 ∧ Q = 0 := by
  have e : aeval (lift f hf) Q * D (lift f hf) = aeval (lift f hf) P := by
    apply unique (s:=s)
    filter_upwards [eq] with t ht
    exact (relation_at hf P Q t).mpr ht
  exact periodic_relation (fun t => (hf t).differentiableAt) hp hd free P Q
    (fun t => (relation_at hf P Q t).mp (congrArg (value t) e))

theorem no_single_parameter (hf : ∀ s, AnalyticAt ℝ f s) (hp : Function.Periodic f d)
    (hd : 0 < d) (free : FreeArc f) :
    δ (inc (lift f hf)) ∉ IntermediateField.adjoin ℂ {inc (lift f hf)} := by
  intro mem
  have rule (P Q : ℂ[X]) (nz : Q ≠ 0) (eq :
      aeval (inc (lift f hf)) Q * δ (inc (lift f hf)) = aeval (inc (lift f hf)) P) : False := by
    rw [δ_inc,aeval_algHom_apply,aeval_algHom_apply,← map_mul] at eq
    exact nz (periodic_relation (fun t => (hf t).differentiableAt) hp hd free P Q
      (fun t => (relation_at hf P Q t).mp (congrArg (value t) (inc_injective eq)))).2
  obtain ⟨P,Q,eq⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ _).mp mem
  by_cases h : aeval (inc (lift f hf)) Q = 0
  · apply rule 0 1 one_ne_zero
    rw [map_one,map_zero,one_mul,eq,h,div_zero]
  · exact rule P Q (fun e => h (by rw [e,map_zero])) (by
      rw [mul_comm]
      exact (eq_div_iff h).mp eq)

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ} {A : Data}

theorem orbit_nonscalar (h : Ready u m) (orb : Orbit m A) :
    (δ (inc (curvature h)) ∉ IntermediateField.adjoin ℂ {inc (curvature h)}) ∨
    (δ (inc (shear h)) ∉ IntermediateField.adjoin ℂ {inc (shear h)}) := by
  obtain ⟨d,hd,_,per,_⟩ := orb.periodic
  rcases orb.generator h with k | v
  · exact Or.inl (no_single_parameter (fun s => (h.analytic s).2.1)
      (fun s => congrArg Prod.fst (per s)) hd k)
  · exact Or.inr (no_single_parameter (fun s => (h.analytic s).2.2.2.2)
      (fun s => congrArg Prod.snd (per s)) hd v)

end QSR.Integration.Ord.AxisField
