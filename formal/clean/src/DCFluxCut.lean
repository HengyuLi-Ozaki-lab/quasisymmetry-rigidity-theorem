import DCBands

/-! A cutoff pulled back from one scalar profile, extended by zero
outside the domain. The support lies in the full closed band. -/
noncomputable section
namespace QSR.DC
open QSR.FrontCarleman QSR.LocalJet QSR.Target QSR.RotationVariation
open Set Filter Metric
open scoped ContDiff Topology

variable {Ω : Set V} {B : Target.Field} {p ψ : Scalar} {w x : V} {r : ℝ}

def cutProfile (r : ℝ) (t : ℝ) :=
  Real.smoothTransition ((r^2 - t^2) / (3*(r/2)^2))

theorem cutProfile_smooth (r : ℝ) : ContDiff ℝ ∞ (cutProfile r) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

theorem cutProfile_one (hr : 0 < r) {t : ℝ} (ht : |t| ≤ r/2) : cutProfile r t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (by positivity)).mpr
  have sq := sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2
  linarith

theorem cutProfile_zero {t : ℝ} (hr : 0 < r) (ht : r ≤ |t|) : cutProfile r t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  exact sub_nonpos.mpr (sq_le_sq.mpr (by rwa [abs_of_pos hr]))

def cutValue (Ω : Set V) (ψ : Scalar) (w : V) (r : ℝ) : Scalar :=
  Ω.indicator fun x => cutProfile r (ψ x-ψ w)

theorem cut_germ (ho : Domain Ω) (hx : x ∈ Ω) (ψ : Scalar) (w : V) (r : ℝ) :
    cutValue Ω ψ w r =ᶠ[𝓝 x] fun y => cutProfile r (ψ y-ψ w) := by
  filter_upwards [ho.isOpen.mem_nhds hx] with y hy using indicator_of_mem hy _

theorem cut_support (hf : Flux Ω B p ψ) (w : V) (hr : 0 < r) :
    tsupport (cutValue Ω ψ w r) ⊆ band Ω ψ w r := by
  apply closure_minimal _ (band_closed hf w r)
  intro x hx
  have h : cutValue Ω ψ w r x ≠ 0 := hx
  unfold cutValue at h
  by_cases mem : x ∈ Ω
  · rw [indicator_of_mem mem] at h
    exact ⟨subset_closure mem,le_of_not_gt fun bad => h (cutProfile_zero hr bad.le)⟩
  · exact (h (indicator_of_not_mem mem _)).elim

def fluxCut (ho : Domain Ω) (hf : Flux Ω B p ψ) (hr : 0 < r)
    (inside : band Ω ψ w r ⊆ Ω) : Smooth where
  value := cutValue Ω ψ w r
  regular := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases hx : x ∈ Ω
    · have sm := smoothAt_of_near hf.smoothFlux (subset_closure hx)
      exact ((cutProfile_smooth r).contDiffAt.comp x (sm.sub contDiffAt_const)).congr_of_eventuallyEq
        (cut_germ ho hx ψ w r)
    · have out : x ∉ tsupport (cutValue Ω ψ w r) := fun e => hx (inside (cut_support hf w hr e))
      exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
        (not_mem_tsupport_iff_eventuallyEq.mp out)

theorem cut_one (ho : Domain Ω) (hf : Flux Ω B p ψ) (hr : 0 < r)
    (hx : x ∈ strip Ω ψ w (r/2)) :
    cutValue Ω ψ w r =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [(strip_open ho hf w (r/2)).mem_nhds hx] with y hy
  rw [cutValue,indicator_of_mem hy.1,cutProfile_one hr hy.2.le]

theorem cut_advection (ho : Domain Ω) (hf : Flux Ω B p ψ) (hr : 0 < r)
    (inside : band Ω ψ w r ⊆ Ω) (x : V) :
    act B (fluxCut ho hf hr inside).value x = 0 := by
  change fderiv ℝ (cutValue Ω ψ w r) x (B x) = 0
  by_cases hx : x ∈ Ω
  · have dt := ((smoothAt_of_near hf.smoothFlux (subset_closure hx)).differentiableAt
      (by simp)).hasFDerivAt.sub_const (ψ w)
    have dp := ((cutProfile_smooth r).differentiable (by simp) (ψ x - ψ w)).hasFDerivAt
    rw [(cut_germ ho hx ψ w r).fderiv_eq]
    change fderiv ℝ (cutProfile r ∘ (fun y => ψ y - ψ w)) x (B x) = 0
    rw [(dp.comp x dt).fderiv,ContinuousLinearMap.comp_apply,← eval_grad,hf.fieldTangent x hx,map_zero]
  · have out : x ∉ tsupport (cutValue Ω ψ w r) := fun e => hx (inside (cut_support hf w hr e))
    rw [(not_mem_tsupport_iff_eventuallyEq.mp out).fderiv_eq]
    simp

end QSR.DC
