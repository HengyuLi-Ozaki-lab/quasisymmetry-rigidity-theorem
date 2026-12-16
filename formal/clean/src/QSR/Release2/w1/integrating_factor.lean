import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A scalar integrating factor on the closed flux range. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology Manifold Interval

namespace QSR.WeakRelabel

private theorem primitive_of_smooth (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) :
    ∃ H : ℝ → ℝ, ContDiff ℝ ∞ H ∧ ∀ s, HasDerivAt H (a s) s := by
  let H := fun s : ℝ => ∫ t in (0 : ℝ)..s, a t
  have d (s : ℝ) : HasDerivAt H (a s) s :=
    intervalIntegral.integral_hasDerivAt_right (ha.continuous.intervalIntegrable 0 s)
      ha.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter ha.continuous.continuousAt
  have eq : deriv H = a := funext fun s => (d s).deriv
  exact ⟨H, contDiff_infty_iff_deriv.mpr
    ⟨fun s => (d s).differentiableAt, eq.symm ▸ ha⟩, d⟩

/-- The primitive of the exponential of a primitive has the prescribed logarithmic slope. -/
theorem exists_increasing_relabel (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ s, 0 < deriv F s) ∧
      ∀ s, deriv (deriv F) s = a s * deriv F s := by
  obtain ⟨H, hH, dH⟩ := primitive_of_smooth a ha
  obtain ⟨F, hF, dF⟩ := primitive_of_smooth (fun s => Real.exp (H s)) hH.exp
  have eq : deriv F = fun s => Real.exp (H s) := funext fun s => (dF s).deriv
  refine ⟨F, hF, fun s => eq ▸ Real.exp_pos _, ?_⟩
  intro s
  rw [eq, ((dH s).exp).deriv, mul_comm]

/-- A smooth scalar function on an open neighbourhood of a closed set agrees there
as germs with a globally smooth scalar function. -/
theorem smooth_extension_on_closed {S U : Set ℝ} {q : ℝ → ℝ}
    (hs : IsClosed S) (hu : IsOpen U) (sub : S ⊆ U) (hq : ContDiffOn ℝ ∞ q U) :
    ∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧ ∀ x ∈ S, a =ᶠ[𝓝 x] q := by
  have dis : Disjoint Uᶜ S := disjoint_left.mpr fun _ hx hy => hx (sub hy)
  obtain ⟨χ, hz, hone, _⟩ := exists_smooth_zero_one_nhds_of_isClosed 𝓘(ℝ)
    hu.isClosed_compl hs dis
  let a := fun s => χ s * q s
  refine ⟨a, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro s
    by_cases h : s ∈ U
    · exact χ.contMDiff.contDiff.contDiffAt.mul (hq.contDiffAt (hu.mem_nhds h))
    · have vanish : a =ᶠ[𝓝 s] (fun _ => (0 : ℝ)) := by
        filter_upwards [eventually_nhdsSet_iff_forall.mp hz s h] with y hy
        simp [a, hy]
      exact contDiffAt_const.congr_of_eventuallyEq vanish
  · intro s hs'
    filter_upwards [eventually_nhdsSet_iff_forall.mp hone s hs'] with y hy
    simp [a, hy]

/-- Nowhere vanishing of the flux profile on the closed value set suffices.
The profiles need only be smooth on an open neighbourhood of that set. -/
theorem smooth_log_slope_of_nonzero {S U : Set ℝ} {c ℓ : ℝ → ℝ}
    (hs : IsClosed S) (hu : IsOpen U) (sub : S ⊆ U)
    (hc : ContDiffOn ℝ ∞ c U) (hl : ContDiffOn ℝ ∞ ℓ U) (hn : ∀ s ∈ S, c s ≠ 0) :
    ∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧ ∀ s ∈ S, c s * a s = -(ℓ s + deriv c s) := by
  let V := {s ∈ U | c s ≠ 0}
  have hv : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro x ⟨hx, hn⟩
    exact inter_mem (hu.mem_nhds hx)
      ((hc.continuousOn.continuousAt (hu.mem_nhds hx)).eventually_ne hn)
  have sub' : S ⊆ V := fun s h => ⟨sub h, hn s h⟩
  have vu : V ⊆ U := fun _ h => h.1
  let q := fun s => -(ℓ s + deriv c s) / c s
  have dc := (contDiffOn_infty_iff_deriv_of_isOpen hu).mp hc |>.2
  have hq : ContDiffOn ℝ ∞ q V :=
    ((hl.mono vu).add (dc.mono vu)).neg.div (hc.mono vu) fun _ h => h.2
  obtain ⟨a, ha, hag⟩ := smooth_extension_on_closed hs hv sub' hq
  refine ⟨a, ha, fun s h => ?_⟩
  rw [(hag s h).self_of_nhds]
  dsimp [q]
  field_simp [hn s h]

/-- Smooth divisibility includes the compatibility at zeros of the generator profile. -/
theorem divisibility_iff_relabel (S : Set ℝ) (c ℓ : ℝ → ℝ) :
    (∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧ ∀ s ∈ S, c s * a s = -(ℓ s + deriv c s)) ↔
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ s, 0 < deriv F s) ∧
      ∀ s ∈ S, c s * deriv (deriv F) s + (ℓ s + deriv c s) * deriv F s = 0 := by
  constructor
  · rintro ⟨a, ha, eq⟩
    obtain ⟨F, hF, hp, ode⟩ := exists_increasing_relabel a ha
    refine ⟨F, hF, hp, fun s hs => ?_⟩
    rw [ode, ← mul_assoc, eq s hs, neg_mul, neg_add_cancel]
  · rintro ⟨F, hF, hp, eq⟩
    have dh := (contDiff_infty_iff_deriv.mp hF).2
    refine ⟨fun s => deriv (deriv F) s / deriv F s,
      (contDiff_infty_iff_deriv.mp dh).2.div dh (fun s => (hp s).ne'), fun s hs => ?_⟩
    rw [← mul_div_assoc, div_eq_iff (hp s).ne', neg_mul]
    exact eq_neg_of_add_eq_zero_left (eq s hs)

#print axioms divisibility_iff_relabel
#print axioms exists_increasing_relabel
#print axioms smooth_extension_on_closed
#print axioms smooth_log_slope_of_nonzero
end QSR.WeakRelabel
