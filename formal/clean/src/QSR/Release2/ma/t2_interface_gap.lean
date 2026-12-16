import QSR.TokamakCarlemanLimit

/-! Extraction of an open zero set from a local squared Carleman estimate. -/
noncomputable section
namespace QSR.TokamakInterfaceGap
open QSR.LocalJet QSR.Target MeasureTheory Metric Filter Set
open scoped Topology

/-- A transverse logarithmic phase may be singular away from the test. -/
theorem compact_weight_integrable {w φ : Scalar} (cw : Continuous w) (compact : HasCompactSupport w)
    (phase : ∀ x∈tsupport w, ContinuousAt φ x) (τ : ℝ) :
    Integrable (fun x => (Real.exp (τ*φ x)*w x)^2) := by
  classical
  let g : Scalar := fun x => (Real.exp (τ*φ x)*w x)^2
  have off {x : V} (h : x∉tsupport w) : g =ᶠ[𝓝 x] 0 := by
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp h] with y hy
    simp [g,hy]
  apply Continuous.integrable_of_hasCompactSupport
  · apply continuous_iff_continuousAt.mpr
    intro x
    by_cases h : x∈tsupport w
    · exact ((Real.continuous_exp.continuousAt.comp ((continuousAt_const (y:=τ)).mul (phase x h))).mul cw.continuousAt).pow 2
    exact continuousAt_const.congr (off h).symm
  · apply HasCompactSupport.of_support_subset_isCompact compact
    intro x hx
    by_cases h : x∈tsupport w
    · exact h
    exact False.elim (hx (off h).self_of_nhds)

/-- The loss on the transition support turns any fixed compact residual into
an exponential remainder, with the unweighted mass as constant. -/
theorem compact_error_below_cutoff {e φ : Scalar} {b τ : ℝ} (ce : Continuous e)
    (compact : HasCompactSupport e) (phase : ∀ x∈tsupport e, ContinuousAt φ x)
    (low : ∀ x, e x≠0 → φ x≤b) (tp : 0≤τ) :
    (∫ x, (Real.exp (τ*φ x)*e x)^2) ≤ (∫ x, (e x)^2)*Real.exp (2*τ*b) := by
  have i := compact_weight_integrable ce compact phase τ
  have e2 : Integrable (fun x => (e x)^2) :=
    (ce.pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two] using compact.mul_right (f' := e))
  rw [←integral_mul_const]
  apply integral_mono i (e2.mul_const _)
  intro x
  by_cases hx : e x=0
  · simp [hx]
  have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (low x hx) (show 0≤2*τ by positivity))
  calc
    _ = (e x)^2*Real.exp (2*τ*φ x) := by rw [show 2*τ*φ x=τ*φ x+τ*φ x by ring,Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)

/-- No cancellation or distributional support assumption is needed. A fixed
open ball with nonzero signal would cost exponentially more than the cutoff.
Only continuity at the point and integrability at the admitted parameters are
required. -/
theorem zero_above_cutoff {w φ : Scalar} {b C : ℝ} {z : V} (cw : ContinuousAt w z)
    (cp : ContinuousAt φ z) (gap : b<φ z)
    (energy : ∀ M : ℝ, ∃ τ ≥ M,
      Integrable (fun x => (Real.exp (τ*φ x)*w x)^2) ∧
      (∫ x, (Real.exp (τ*φ x)*w x)^2) ≤ C*Real.exp (2*τ*b)) : w z=0 := by
  by_contra nz
  let c := (b+φ z)/2
  let d := (w z)^2/2
  have cb : b<c := by dsimp [c]; linarith
  have csmall : c<φ z := by dsimp [c]; linarith
  have dp : 0<d := by dsimp [d]; positivity
  have dsmall : d<(w z)^2 := by dsimp [d]; linarith only [sq_pos_of_ne_zero nz]
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp
    ((cp.eventually (Ioi_mem_nhds csmall)).and ((cw.pow 2).eventually (Ioi_mem_nhds dsmall)))
  let s := ball z r
  let m := volume.real s*d
  have volPos : 0<volume.real s := ENNReal.toReal_pos (measure_ball_pos volume z rp).ne' measure_ball_lt_top.ne
  have mp : 0<m := mul_pos volPos dp
  have unbounded : Tendsto (fun τ : ℝ => m*Real.exp (τ*(2*(c-b)))) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (show 0<2*(c-b) by linarith))).const_mul_atTop mp
  obtain ⟨M,big⟩ := eventually_atTop.mp (unbounded.eventually_gt_atTop C)
  obtain ⟨τ,large,intg,est⟩ := energy (max M 0)
  have tp : 0≤τ := (le_max_right _ _).trans large
  let g : Scalar := fun x => (Real.exp (τ*φ x)*w x)^2
  have pt (x : V) (hx : x∈s) : Real.exp (2*τ*c)*d ≤ g x := by
    obtain ⟨px,wx⟩ := sub hx
    change c<φ x at px
    change d<(w x)^2 at wx
    have expBound : Real.exp (2*τ*c) ≤ Real.exp (2*τ*φ x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left px.le (by positivity))
    calc
      _ ≤ Real.exp (2*τ*φ x)*(w x)^2 := mul_le_mul expBound wx.le dp.le (Real.exp_pos _).le
      _ = g x := by
        rw [show 2*τ*φ x=τ*φ x+τ*φ x by ring,Real.exp_add]
        dsimp [g]; ring
  have integral := setIntegral_mono_on (μ:=volume) (integrableOn_const.mpr (Or.inr measure_ball_lt_top))
    intg.integrableOn isOpen_ball.measurableSet pt
  rw [setIntegral_const,smul_eq_mul] at integral
  have allx : 0 ≤ᵐ[volume] g := .of_forall fun x => sq_nonneg _
  have bound := integral.trans ((setIntegral_le_integral intg allx).trans est)
  have scaled : m*Real.exp (τ*(2*(c-b))) ≤ C := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos (2*τ*b))
    rw [mul_assoc,←Real.exp_add,show τ*(2*(c-b))+2*τ*b=2*τ*c by ring]
    dsimp [m]
    linarith only [bound]
  exact (not_lt_of_ge scaled) (big τ ((le_max_left _ _).trans large))

/-- The sequence of actual elliptic parameters is unbounded, so the eventual
integer-indexed estimate forces the test to vanish at every point of the
higher-phase open region of any patch on which the phase is continuous. -/
theorem compact_quarter_sequence_zero {w φ : Scalar} {b C : ℝ} (cw : Continuous w)
    (compact : HasCompactSupport w) (phase : ∀ x∈tsupport w, ContinuousAt φ x)
    (energy : ∀ᶠ N : ℕ in atTop, let τ := (N:ℝ)+1/4
      (∫ x, (Real.exp (τ*φ x)*w x)^2) ≤ C*Real.exp (2*τ*b)) :
    ∀ z, ContinuousAt φ z → b<φ z → w z=0 := by
  intro z cp gap
  apply zero_above_cutoff cw.continuousAt cp gap (C:=C)
  intro M
  obtain ⟨m,hm⟩ := exists_nat_gt M
  obtain ⟨n,large⟩ := eventually_atTop.mp energy
  let N := max m n
  have height : M≤(N:ℝ)+1/4 := by
    have h : (m:ℝ)≤N := by exact_mod_cast le_max_left m n
    linarith
  exact ⟨(N:ℝ)+1/4,height,compact_weight_integrable cw compact phase _,large N (le_max_right _ _)⟩

#print axioms compact_weight_integrable
#print axioms compact_error_below_cutoff
#print axioms zero_above_cutoff
#print axioms compact_quarter_sequence_zero
end QSR.TokamakInterfaceGap
