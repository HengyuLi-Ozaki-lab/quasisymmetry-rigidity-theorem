import QSR.AxisJerkScalars
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A single-valued continuous law for a magnetic scalar rate on a closed axis
forces that rate to vanish, including when the parametrization reverses the field. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.FluxTransport Matrix Set MeasureTheory

open scoped ContDiff

private theorem periodic_monotone_eq {H : ℝ → ℝ} {L : ℝ}
    (pos : 0 < L) (per : Function.Periodic H L) (mono : Monotone H) (s t : ℝ) :
    H s = H t := by
  have bound (x y : ℝ) : H x ≤ H y := by
    obtain ⟨n,hn⟩ := exists_nat_ge ((x-y)/L)
    have h := (div_le_iff₀ pos).mp hn
    exact (mono (show x ≤ y + (n:ℝ)*L by linarith)).trans_eq (per.nat_mul n y)
  exact le_antisymm (bound s t) (bound t s)

/-- On the critical axis of an original input, a continuous autonomous rate law
for any differentiable scalar has identically zero magnetic rate. -/
theorem strongQS_axis_autonomous_scalar_rate {Ω : Set V} {B u : Field} {p ψ g : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {f : ℝ → ℝ} (hf : Continuous f)
    (dg : ∀ x ∈ closure Ω, grad ψ x = 0 → DifferentiableAt ℝ g x)
    (law : ∀ x ∈ closure Ω, grad ψ x = 0 → fderiv ℝ g x (B x) = f (g x)) :
    ∀ x ∈ closure Ω, grad ψ x = 0 → fderiv ℝ g x (B x) = 0 := by
  obtain ⟨γ,curve,hin,crit,hd⟩ := hq.flux.axis
  have mem t := subset_closure (hin (mem_range_self t))
  have zero t := (crit _ (mem t)).mpr (mem_range_self t)
  have bn t := he.nonzero _ (mem t)
  have tan := flux_axis_tangency ho he hq.flux curve hin zero hd
  let q := fun t => (B (γ t) ⬝ᵥ deriv γ t)/(B (γ t) ⬝ᵥ B (γ t))
  have vel t : deriv γ t = q t • B (γ t) := by
    obtain ⟨r,hr⟩ := tan t
    have rn : r ≠ 0 := by
      intro e
      exact bn t (by rw [hr,e,zero_smul])
    have sn := dotProduct_self_eq_zero.not.mpr (curve.2.1 t)
    have qr : q t * r = 1 := by
      simp only [q,hr,smul_dotProduct,dotProduct_smul,smul_eq_mul]
      field_simp
      ring
    rw [hr,smul_smul,qr,one_smul]
  have nz (t : ℝ) : q t ≠ 0 := by
    intro z
    exact curve.2.1 t (by rw [vel t,z,zero_smul])
  have bc : Continuous (B ∘ γ) := continuous_iff_continuousAt.mpr fun t =>
    (smoothAt_of_near he.smoothB (mem t)).continuousAt.comp curve.1.continuous.continuousAt
  have qc : Continuous q :=
    (((dotCLM.continuous.comp bc).clm_apply (curve.1.continuous_deriv (by simp))).div
      ((dotCLM.continuous.comp bc).clm_apply bc) (fun t => dotProduct_self_eq_zero.not.mpr (bn t)))
  have same (t : ℝ) : 0 < q 0 * q t := by
    rcases lt_or_gt_of_ne (nz 0) with a|a <;> rcases lt_or_gt_of_ne (nz t) with b|b
    · exact mul_pos_of_neg_of_neg a b
    · obtain ⟨s,e⟩ := intermediate_value_univ 0 t qc ⟨a.le,b.le⟩
      exact (nz s e).elim
    · obtain ⟨s,e⟩ := intermediate_value_univ t 0 qc ⟨b.le,a.le⟩
      exact (nz s e).elim
    · exact mul_pos a b
  let H := fun t => q 0 * ∫ r in (0:ℝ)..g (γ t), f r
  have derH (t : ℝ) : HasDerivAt H (q 0 * q t * f (g (γ t))^2) t := by
    have d := (dg _ (mem t) (zero t)).hasFDerivAt.comp_hasDerivAt t
      (curve.1.differentiable (by simp) t).hasDerivAt
    rw [vel t,map_smul,law _ (mem t) (zero t)] at d
    have h := (((hf.integral_hasStrictDerivAt 0 (g (γ t))).hasDerivAt.comp t d).const_mul (q 0))
    convert h using 1 <;> simp only [smul_eq_mul] <;> ring
  have per : Function.Periodic H (2*Real.pi) := by
    intro t
    have e := (curve.2.2 (t+2*Real.pi) t).mpr ⟨1,by simp⟩
    change q 0 * _ = q 0 * _
    simp only [H,e]
  have mono := monotone_of_deriv_nonneg (fun t => (derH t).differentiableAt) (fun t => by
    rw [(derH t).deriv]
    exact mul_nonneg (same t).le (sq_nonneg _))
  have eqn : H = fun _ => H 0 := funext fun t =>
    periodic_monotone_eq (mul_pos (by norm_num) Real.pi_pos) per mono t 0
  intro x hx hz
  obtain ⟨t,rfl⟩ := (crit x hx).mp hz
  have d := (derH t).deriv
  rw [eqn,deriv_const] at d
  exact (law _ hx hz).trans (pow_eq_zero ((mul_eq_zero.mp d.symm).resolve_left (same t).ne'))

/-- Applied to the raw magnetic acceleration, this rules out a nonconstant
curvature profile with a continuous single-valued magnetic rate. -/
theorem strongQS_axis_acceleration_autonomous_const {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {f : ℝ → ℝ} (hf : Continuous f)
    (law : ∀ x ∈ closure Ω, grad ψ x = 0 →
      fderiv ℝ (strength (material B B)) x (B x) = f (strength (material B B) x)) :
    ∃ c : ℝ, ∀ x ∈ closure Ω, grad ψ x = 0 → strength (material B B) x = c := by
  let g := strength (material B B)
  have dg (x : V) (hx : x ∈ closure Ω) : DifferentiableAt ℝ g x := by
    have bs := smoothAt_of_near he.smoothB hx
    have ad := (((bs.fderiv_right (m := ∞) (by simp)).clm_apply bs).differentiableAt (by simp))
    exact (dotCLM.hasFDerivAt_of_bilinear ad.hasFDerivAt ad.hasFDerivAt).differentiableAt
  have vanish := strongQS_axis_autonomous_scalar_rate (g := g) ho he hq hf
    (fun x hx _ => dg x hx) law
  obtain ⟨γ,curve,hin,crit,hd⟩ := hq.flux.axis
  have mem t := subset_closure (hin (mem_range_self t))
  have zero t := (crit _ (mem t)).mpr (mem_range_self t)
  have uniform := (axis_field_trace_const_iff curve (flux_axis_tangency ho he hq.flux curve hin zero hd)
    (fun t => he.nonzero _ (mem t)) (fun t => dg _ (mem t))).mpr (fun t => vanish _ (mem t) (zero t))
  refine ⟨g (γ 0),?_⟩
  intro x hx hz
  obtain ⟨t,rfl⟩ := (crit x hx).mp hz
  exact uniform t

#print axioms strongQS_axis_autonomous_scalar_rate
#print axioms strongQS_axis_acceleration_autonomous_const
end QSR.Target
