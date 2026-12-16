import QSR.TokamakFluxFront

/-! One-sided traces of the two genuine smooth rotational defects across a
regular magnetic flux surface, using the ambient three-dimensional derivatives. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport Set Filter Matrix
open scoped Topology ContDiff

/-- An interior point at positive flux distance from `α`, with nonzero
flux differential, belongs to the closure of the strictly closer side. -/
theorem tokamak_regular_flux_front_closure {Ω : Set V} {ψ : Scalar} {α : ℝ} {z : V}
    (op : IsOpen Ω) (hz : z∈Ω) (cts : ContinuousAt ψ z) (pos : 0 < |ψ z-α|) (reg : grad ψ z≠0) :
    z∈closure (Ω ∩ {y : V | |ψ y-α| < |ψ z-α|}) := by
  by_contra miss
  have away := not_frequently.mp (fun h => miss (mem_closure_iff_frequently.mpr h))
  have low : ∀ᶠ y in 𝓝 z, |ψ z-α| ≤ |ψ y-α| := by
    filter_upwards [away,op.mem_nhds hz] with y yn hy using le_of_not_gt fun h => yn ⟨hy,h⟩
  have nz := sub_ne_zero.mp (abs_pos.mp pos)
  have derivative : fderiv ℝ ψ z = 0 := by
    rcases lt_or_gt_of_ne nz with lt|gt
    · have high : IsLocalMax ψ z := by
        filter_upwards [low,cts.eventually_lt continuousAt_const lt] with y order neg
        rw [abs_of_neg (sub_neg.mpr lt),abs_of_neg (sub_neg.mpr neg)] at order
        linarith
      exact high.fderiv_eq_zero
    · have minimum : IsLocalMin ψ z := by
        filter_upwards [low,continuousAt_const.eventually_lt cts gt] with y order plus
        rw [abs_of_pos (sub_pos.mpr gt),abs_of_pos (sub_pos.mpr plus)] at order
        linarith
      exact minimum.fderiv_eq_zero
  apply reg
  ext i; simp [grad,derivative]

/-- Every full Fréchet derivative of a smooth field has zero trace from an
open zero side. The limit point need only lie inside the ambient smooth set. -/
theorem tokamak_jets_zero_at_open_side_closure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω D : Set V} {f : V → E} {z : V} (op : IsOpen Ω) (hz : z∈Ω)
    (smooth : ContDiffOn ℝ ∞ f Ω) (dopen : IsOpen D) (reach : z∈closure D) (zero : ∀ y∈D,f y=0) :
    ∀ n : ℕ, iteratedFDeriv ℝ n f z = 0 := by
  intro n
  have near : ContinuousAt (iteratedFDeriv ℝ n f) z := by
    have cw := smooth.continuousOn_iteratedFDerivWithin (m:=n)
      (WithTop.coe_le_coe.mpr (show (n:ℕ∞)≤⊤ from le_top)) op.uniqueDiffOn
    have co : ContinuousOn (iteratedFDeriv ℝ n f) Ω := cw.congr (iteratedFDerivWithin_of_isOpen n op).symm
    exact co.continuousAt (op.mem_nhds hz)
  apply tendsto_nhds_unique_of_frequently_eq near continuousAt_const
  apply (mem_closure_iff_frequently.mp reach).mono
  intro y hy
  have germ : f =ᶠ[𝓝 y] fun _ => (0:E) := by
    filter_upwards [dopen.mem_nhds hy] with w hw using zero w hw
  have within : f =ᶠ[𝓝[univ] y] fun _ => (0:E) := by simpa using germ
  have eqU := within.iteratedFDerivWithin_eq (𝕜:=ℝ) germ.self_of_nhds n
  simpa only [iteratedFDerivWithin_univ,iteratedFDeriv_zero_fun,Pi.zero_apply] using eqU

/-- Flat ambient jets of both physical defects at one explicitly regular
interior point. The set where the defects vanish is a strict one-sided band. -/
theorem tokamak_regular_flux_front_defect_jets {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) {a o z : V} {α : ℝ}
    (hz : z∈Ω) (pos : 0 < |ψ z-α|) (reg : grad ψ z≠0)
    (covered : ∀ y∈Ω, |ψ y-α| < |ψ z-α| →
      variation (K a o) B y=0 ∧ act (K a o) ψ y=0) :
    ∀ n : ℕ, iteratedFDeriv ℝ n (variation (K a o) B) z = 0 ∧ iteratedFDeriv ℝ n (act (K a o) ψ) z = 0 := by
  let D := Ω ∩ {y : V | |ψ y-α| < |ψ z-α|}
  have sb (y : V) (hy : y∈Ω) := smoothAt_of_near he.smoothB (subset_closure hy)
  have sp (y : V) (hy : y∈Ω) := smoothAt_of_near hq.flux.smoothFlux (subset_closure hy)
  have sk : ContDiff ℝ ∞ (K a o) := (crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)
  have v : ContDiffOn ℝ ∞ (variation (K a o) B) Ω := by
    intro y hy
    exact ((((sb y hy).fderiv_right (m:=∞) (by simp)).clm_apply sk.contDiffAt).sub
      ((sk.contDiffAt.fderiv_right (m:=∞) (by simp)).clm_apply (sb y hy))).contDiffWithinAt
  have kpsi : ContDiffOn ℝ ∞ (act (K a o) ψ) Ω := fun y hy =>
    (((sp y hy).fderiv_right (m:=∞) (by simp)).clm_apply sk.contDiffAt).contDiffWithinAt
  have ac : ContinuousOn (fun y => |ψ y-α|) Ω := fun y hy =>
    (((sp y hy).continuousAt.sub continuousAt_const).abs).continuousWithinAt
  have dopen : IsOpen D := ac.isOpen_inter_preimage ho.isOpen isOpen_Iio
  have reach : z∈closure D := tokamak_regular_flux_front_closure ho.isOpen hz (sp z hz).continuousAt pos reg
  intro n
  exact ⟨tokamak_jets_zero_at_open_side_closure ho.isOpen hz v dopen reach (fun y hy => (covered y hy.1 hy.2).1) n,
    tokamak_jets_zero_at_open_side_closure ho.isOpen hz kpsi dopen reach (fun y hy => (covered y hy.1 hy.2).2) n⟩

/-- At a common positive flux distance from the axis, every interior point
is regular under the axis-value hypothesis, and both defects vanish to all orders. -/
theorem tokamak_flux_defect_jets_on_level {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) {a o : V} {α ρ : ℝ}
    (positive : 0<ρ) (axisValue : ∀ x∈closure Ω, grad ψ x=0 → ψ x=α)
    (covered : ∀ y∈Ω, |ψ y-α|<ρ → variation (K a o) B y=0 ∧ act (K a o) ψ y=0) :
    ∀ z∈Ω, |ψ z-α|=ρ → ∀ n : ℕ, iteratedFDeriv ℝ n (variation (K a o) B) z=0 ∧
      iteratedFDeriv ℝ n (act (K a o) ψ) z=0 := by
  intro z hz level
  have pos : 0 < |ψ z-α| := level ▸ positive
  have reg : grad ψ z≠0 := fun zero => (sub_ne_zero.mp (abs_pos.mp pos)) (axisValue z (subset_closure hz) zero)
  exact tokamak_regular_flux_front_defect_jets ho he hq hz pos reg (fun y hy lt => covered y hy (lt.trans_le level.le))

#print axioms tokamak_regular_flux_front_closure
#print axioms tokamak_jets_zero_at_open_side_closure
#print axioms tokamak_regular_flux_front_defect_jets
#print axioms tokamak_flux_defect_jets_on_level
end QSR.Target
