import QSR.TokamakInnerCommutator
import QSR.TokamakCarlemanAbsorption
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Removing genuine inner and outer cutoffs in the physical weighted
inequality around a smooth circular magnetic axis. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.TokamakScalarCommutator
open QSR.TokamakOperatorBound Set Metric Filter MeasureTheory Finset
open scoped Topology ContDiff ENNReal
open private physical_norm_bounds from QSR.TokamakCutoffDecay
open private operator_smooth length_shift from QSR.TokamakOuterResidual
open private cut_regular annulus word_order from QSR.TokamakInnerCommutator
open private operator_germ operator_zero from QSR.TokamakOuterResidual
open private open_ball length_cont from QSR.TokamakCarlemanLimit

/-- Actual scalar cutoff applied to each physical component. -/
def tokamakDoubleTest (x : V) (r ρ : ℝ) (f : Scalar) (y : V) : ℝ :=
  (tokamakRadialCutoff x r y * tokamakAnnularCut true x ρ y) * f y

private abbrev labels := Fin 3 → Option (Word 3) → Scalar
/-- Sum of weighted physical L² norms of the supplied finite list of
commutators. Its coefficients are fixed before either limit. -/
def tokamakCutoffErrorMass (x : V) (H : ℝ → ℝ) (b : Fin 3 → Option (Word 3) → ℝ)
    (E : Fin 3 → Option (Word 3) → Scalar) : ℝ≥0∞ :=
  ∑ i, ∑ t, ENNReal.ofReal (b i t) * eLpNorm (fun y => Real.exp (H (-Real.log (cartLength (y-x)))) * E i t y) 2 volume

private def outer (L : Coefficients) (U : Field) (x : V) (r : ℝ) : labels :=
  fun i t => tokamakOuterCommutator L x r t (fun z => U z i)
private def both (L : Coefficients) (U : Field) (x : V) (r ρ : ℝ) : labels :=
  fun i t => tokamakDoubleCommutator L x r ρ t (fun z => U z i)

private theorem inner_meas {O : Set V} (op : IsOpen O) (L : Coefficients)
    (sl : ∀ j k, ContDiffOn ℝ ∞ (L (.second j k)) O) (x : V) {ρ : ℝ} (hp : 0<ρ)
    (ball : closedBall x (2*ρ) ⊆ O) {f : Scalar} (sf : ContDiffOn ℝ ∞ f O) (t : Option (Word 3))
    (H : ℝ → ℝ) (hH : Measurable H) :
    AEStronglyMeasurable (fun y => Real.exp (H (-Real.log (cartLength (y-x)))) *
      tokamakInnerCommutator true L x ρ t f y) volume := by
  let D := closedBall x (2*ρ)
  let G := tokamakInnerCommutator true L x ρ t f
  have sm : ContDiffOn ℝ ∞ G O := by
    have sc := (cut_regular true x hp).1.contDiffOn (s := O)
    exact (operator_smooth op L sl (sc.mul sf) t).sub (sc.mul (operator_smooth op L sl sf t))
  have ind : D.indicator G = G := by
    funext y
    by_cases h : y ∈ D
    · exact indicator_of_mem h G
    · rw [indicator_of_not_mem h]
      by_contra nz
      apply h
      rw [mem_closedBall,dist_eq_norm]
      exact (physical_norm_bounds _).1.trans (annulus true L x hp t f (Ne.symm nz)).2
  have ms : MeasurableSet D := isClosed_closedBall.measurableSet
  have ag : AEStronglyMeasurable G volume := by
    rw [← ind]
    exact (aestronglyMeasurable_indicator_iff ms).mpr ((sm.continuousOn.mono ball).aestronglyMeasurable ms)
  have weight : Measurable (fun y => Real.exp (H (-Real.log (cartLength (y-x))))) :=
    Real.continuous_exp.measurable.comp (hH.comp ((Real.measurable_log.comp (length_shift x).measurable).neg))
  exact weight.aestronglyMeasurable.mul ag

private theorem split_bound {O : Set V} (op : IsOpen O) (L : Coefficients)
    (sl : ∀ j k, ContDiffOn ℝ ∞ (L (.second j k)) O) {U : Field} (su : ContDiffOn ℝ ∞ U O)
    (x : V) {r ρ : ℝ} (hp : 0 < ρ) (sep : 2*ρ < r) (ball : closedBall x (2*r) ⊆ O)
    (H : ℝ → ℝ) (hH : Measurable H) (mono : MonotoneOn H (Icc (-Real.log (2*r)) (-Real.log r)))
    (b : Fin 3 → Option (Word 3) → ℝ) :
    tokamakCutoffErrorMass x H b (both L U x r ρ) ≤
      tokamakCutoffErrorMass x H b (fun i t y => both L U x r ρ i t y - outer L U x r i t y) +
      tokamakCutoffErrorMass x H b (outer L U x r) := by
  let wt := fun y => Real.exp (H (-Real.log (cartLength (y-x))))
  have sf (i : Fin 3) : ContDiffOn ℝ ∞ (fun z => U z i) O :=
    (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).contDiff.comp_contDiffOn su
  unfold tokamakCutoffErrorMass
  simp only [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro t _
  rw [← mul_add]
  apply mul_le_mul_left'
  let G := both L U x r ρ i t
  let F := outer L U x r i t
  let diff := fun y => wt y * (G y - F y)
  let out := fun y => wt y * F y
  have split : diff = fun y => wt y * tokamakInnerCommutator true L x ρ t (fun z => U z i) y := by
    funext y
    exact congrArg (wt y * ·) (tokamak_double_commutator_split L x hp sep t _ y)
  have meas : AEStronglyMeasurable diff volume := split ▸ inner_meas op L sl x hp
    ((closedBall_subset_closedBall (by linarith)).trans ball) (sf i) t H hH
  have outerMeas : AEStronglyMeasurable out volume :=
    (tokamak_outer_commutator_memLp op L sl x (by linarith) ball t _ (sf i) H hH mono).1
  have val : (fun y => wt y * G y) = diff + out := by
    funext y
    change wt y * G y = wt y * (G y - F y) + wt y * F y
    ring
  change eLpNorm (fun y => wt y * G y) 2 volume ≤ eLpNorm diff 2 volume + eLpNorm out 2 volume
  rw [val]
  exact eLpNorm_add_le meas outerMeas (by norm_num)

private theorem missing_limit {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (an : a ≠ 0) (rp : 0 < R₂)
    (circle : ∀ y : V, (y ∈ closure Ω ∧ grad ψ y = 0) ↔
      a ⬝ᵥ (y-o) = 0 ∧ (y-o) ⬝ᵥ (y-o) = R₂)
    {x : V} (hx : x ∈ closure Ω) (hc : grad ψ x = 0) :
    let U := corrected (K a o) B p
    Tendsto (fun ρ => eLpNorm (fun y => tokamakRadialCutoff x ρ y * cartLength (U y)) 2 volume)
      (𝓝[>] 0) (𝓝 0) := by
  intro U
  apply strongQS_axis_inner_residual_limit ho he hq an rp circle hx hc _ 0 3 (by norm_num)
  filter_upwards [self_mem_nhdsWithin] with ρ hp
  have cs := (tokamak_radial_cutoff_values x (show 0<ρ from hp)).2
  intro y nz
  have lo : cartLength (y-x) ≤ 2*ρ := by
    by_contra! large
    exact nz (by rw [(cs y).2.2.2 large.le,zero_mul])
  refine ⟨lo,?_⟩
  have nn : 0 ≤ cartLength (U y) := Real.sqrt_nonneg _
  rw [abs_mul,abs_of_nonneg (cs y).1,abs_of_nonneg nn,pow_zero,div_one]
  apply (mul_le_of_le_one_left nn (cs y).2.1).trans
  apply (physical_norm_bounds (U y)).2.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h := single_le_sum (f := fun j : Fin 4 => ‖iteratedFDeriv ℝ j.val U y‖)
    (fun j _ => norm_nonneg _) (mem_univ (0 : Fin 4))
  simpa only [Fin.val_zero,norm_iteratedFDeriv_zero] using h

/-- The local norm of the uncut physical field is at most the double-test
norm and the norm of a term supported on the shrinking central ball. -/
private theorem recover {U : Field} {x : V} {r₁ r ρ : ℝ} (hr : 0<r) (order : r₁ ≤ r) (hp : 0<ρ)
    (su : ContinuousOn U (tokamakEuclideanBall x r₁)) :
    tokamakBallL2 U x r₁ ≤ eLpNorm (tokamakDoubleTest x r ρ (fun y => cartLength (U y))) 2
      (volume.restrict (tokamakEuclideanBall x r₁)) +
      eLpNorm (fun y => tokamakRadialCutoff x ρ y * cartLength (U y)) 2 volume := by
  let D := tokamakEuclideanBall x r₁
  let μ := volume.restrict D
  let g := tokamakDoubleTest x r ρ (fun y => cartLength (U y))
  let h := fun y => tokamakRadialCutoff x ρ y * cartLength (U y)
  have Dm : MeasurableSet D := (open_ball _ _).measurableSet
  have cont := length_cont.comp_continuousOn su
  have cg : ContinuousOn g D := (((tokamak_radial_cutoff_values x hr).1.continuous.mul
    (cut_regular true x hp).1.continuous).continuousOn).mul cont
  have ch : ContinuousOn h D := (tokamak_radial_cutoff_values x hp).1.continuous.continuousOn.mul cont
  have same : (fun y => cartLength (U y)) =ᵐ[μ] g+h := by
    filter_upwards [ae_restrict_mem (μ := volume) Dm] with y hy
    have s : cartLength (y-x) < r₁ := hy
    have one := ((tokamak_radial_cutoff_values x hr).2 y).2.2.1 (s.le.trans order)
    simp only [Pi.add_apply,g,h,tokamakDoubleTest,tokamakAnnularCut,if_true,one,one_mul]
    ring
  change eLpNorm _ 2 μ ≤ eLpNorm g 2 μ + eLpNorm h 2 volume
  rw [eLpNorm_congr_ae same]
  exact (eLpNorm_add_le (cg.aestronglyMeasurable Dm) (ch.aestronglyMeasurable Dm) (by norm_num)).trans
    (add_le_add_left (eLpNorm_restrict_le h 2 volume D) _)

/-- A post-absorption estimate on the actual double-cutoff test. Both norms
and the signed commutators in this premise are those of physical functions. -/
def TokamakAbsorbedDoubleCutoff (L : Coefficients) (U : Field) (x : V) (r₁ r τ A : ℝ)
    (H : ℝ → ℝ) (b : Fin 3 → Option (Word 3) → ℝ) : Prop :=
  ∀ᶠ ρ : ℝ in 𝓝[>] 0,
    ENNReal.ofReal (τ^2 * Real.exp (H (-Real.log r₁))) *
      eLpNorm (tokamakDoubleTest x r ρ (fun y => cartLength (U y))) 2
        (volume.restrict (tokamakEuclideanBall x r₁)) ≤
    ENNReal.ofReal A * tokamakCutoffErrorMass x H b (fun i t =>
      tokamakDoubleCommutator L x r ρ t (fun z => U z i))

/-- Removing the actual cutoffs on one field and one coefficient patch.
The outer constant is selected before τ or H, and the only estimate assumed
on the field is on the punctured, compactly supported double test. -/
theorem strongQS_axis_remove_physical_cutoffs {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (an : a ≠ 0) (rp : 0 < R₂)
    (circle : ∀ y : V, (y ∈ closure Ω ∧ grad ψ y = 0) ↔ a ⬝ᵥ (y-o) = 0 ∧ (y-o) ⬝ᵥ (y-o) = R₂)
    {x : V} (hx : x ∈ closure Ω) (hc : grad ψ x = 0) {O : Set V} (op : IsOpen O)
    (mark : x ∈ O) (inside : O ⊆ Ω) (L : Coefficients) (sl : ∀ j k, ContDiffOn ℝ ∞ (L (.second j k)) O)
    {r₁ r A : ℝ} (h₁ : 0 < r₁) (gap : r₁ < r) (ball : closedBall x (2*r) ⊆ O) (ha : 0 ≤ A)
    (b : Fin 3 → Option (Word 3) → ℝ) (hb : ∀ i t, 0 ≤ b i t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℝ) (H : ℝ → ℝ), Measurable H →
      MonotoneOn H (Icc (-Real.log (2*r)) (-Real.log r)) → TokamakInnerWeightBound x H →
      TokamakAbsorbedDoubleCutoff L (corrected (K a o) B p) x r₁ r τ A H b →
      ENNReal.ofReal (τ^2 * Real.exp (H (-Real.log r₁))) * tokamakBallL2 (corrected (K a o) B p) x r₁ ≤
        ENNReal.ofReal (C * Real.exp (H (-Real.log r))) := by
  let U := corrected (K a o) B p
  have hr := h₁.trans gap
  have su : ContDiffOn ℝ ∞ U O := fun y hy => (tokamak_corrected_regular he (subset_closure (inside hy)) a o).1.contDiffWithinAt
  have sub : tokamakEuclideanBall x r₁ ⊆ O := by
    intro y hy
    apply ball
    rw [mem_closedBall,dist_eq_norm]
    have hy' : cartLength (y-x) < r₁ := hy
    exact (physical_norm_bounds _).1.trans (by linarith)
  obtain ⟨C,hC,out⟩ := tokamak_outer_residual_L2 op L sl U su x hr ball b hb
  refine ⟨A*C,mul_nonneg ha hC,?_⟩
  intro τ H meas mono wh absorbed
  let X := ENNReal.ofReal (τ^2 * Real.exp (H (-Real.log r₁)))
  let Y := ENNReal.ofReal A
  let Vout := ENNReal.ofReal (C * Real.exp (H (-Real.log r)))
  let err := fun ρ => tokamakCutoffErrorMass x H b (fun i t y => both L U x r ρ i t y - outer L U x r i t y)
  let miss := fun ρ => eLpNorm (fun y => tokamakRadialCutoff x ρ y * cartLength (U y)) 2 volume
  have e0 : Tendsto err (𝓝[>] 0) (𝓝 0) := strongQS_axis_double_cutoff_residual_limit_for ho he hq an rp circle
    hx hc L (fun j k => ((sl j k).contDiffAt (op.mem_nhds mark)).continuousAt) hr H wh b
  have m0 : Tendsto miss (𝓝[>] 0) (𝓝 0) := missing_limit ho he hq an rp circle hx hc
  have small : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ < r/2 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hr))
  have bounded : ∀ᶠ ρ : ℝ in 𝓝[>] 0, X * tokamakBallL2 U x r₁ ≤ Y*(err ρ + Vout) + X*miss ρ := by
    filter_upwards [self_mem_nhdsWithin,small,absorbed] with ρ hp near cut
    have pos : 0 < ρ := hp
    have split := split_bound op L sl su x pos (by linarith : 2*ρ<r) ball H meas mono b
    have physical := recover hr gap.le pos (su.continuousOn.mono sub)
    calc
      _ ≤ X * (eLpNorm (tokamakDoubleTest x r ρ (fun y => cartLength (U y))) 2
          (volume.restrict (tokamakEuclideanBall x r₁))) + X*miss ρ := by
        rw [← mul_add]; exact mul_le_mul_left' physical _
      _ ≤ Y * tokamakCutoffErrorMass x H b (both L U x r ρ) + X*miss ρ := add_le_add_right cut _
      _ ≤ _ := add_le_add_right (mul_le_mul_left' (split.trans (add_le_add_left (out H mono) _)) _) _
  have lhs : Tendsto (fun ρ : ℝ => Y*(err ρ + Vout) + X*miss ρ) (𝓝[>] 0) (𝓝 (Y*Vout)) := by
    have right := ENNReal.Tendsto.const_mul (a := X) m0 (Or.inr ENNReal.ofReal_ne_top)
    have left := ENNReal.Tendsto.const_mul (a := Y) (e0.add_const Vout) (Or.inr ENNReal.ofReal_ne_top)
    simpa only [zero_add,mul_zero,add_zero] using left.add right
  have final := le_of_tendsto_of_tendsto tendsto_const_nhds lhs bounded
  apply final.trans_eq
  dsimp [Y,Vout]
  rw [mul_assoc,ENNReal.ofReal_mul ha]

/-- The punctured test estimate may have a different common profile for each
parameter in an unbounded set. Radii, PDE weights and constants are fixed. -/
def TokamakLocalAbsorbedEstimate (L : Coefficients) (U : Field) (x : V) (O : Set V) : Prop :=
  ∃ r₁ r c A : ℝ, ∃ b : Fin 3 → Option (Word 3) → ℝ,
    0 < r₁ ∧ r₁ < r ∧ closedBall x (2*r) ⊆ O ∧ 0 < c ∧ 0 ≤ A ∧ (∀ i t, 0 ≤ b i t) ∧
    ∀ M : ℝ, ∃ τ ≥ M, ∃ H : ℝ → ℝ, Measurable H ∧
      MonotoneOn H (Icc (-Real.log (2*r)) (-Real.log r)) ∧ TokamakInnerWeightBound x H ∧
      c*τ*Real.log (r/r₁) ≤ H (-Real.log r₁) - H (-Real.log r) ∧
      TokamakAbsorbedDoubleCutoff L U x r₁ r τ A H b

/-- Conditional whole tube from estimates on true compactly supported
punctured tests. The scalar coefficients of the actual equilibrium, its
physical fourth-order inequality and ellipticity all use the same profile. -/
theorem strongQS_tube_of_absorbed_double_cutoffs {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (an : a ≠ 0) (rp : 0 < R₂)
    (circle : ∀ y : V, (y ∈ closure Ω ∧ grad ψ y = 0) ↔ a ⬝ᵥ (y-o) = 0 ∧ (y-o) ⬝ᵥ (y-o) = R₂)
    (est : ∀ α : Scalar, ∀ x ∈ closure Ω, grad ψ x = 0 → α x = 0 → ∀ (O : Set V) (K₀ : ℝ),
      IsOpen O → x ∈ O → O ⊆ Ω → 0 < K₀ →
      (∀ t, ContDiffOn ℝ ∞ (tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α) t) O) →
      (∀ y ∈ O, TokamakFourthOrderBounds B p α y K₀ ∧ ∀ ξ : V, (ξ ⬝ᵥ ξ)/2 ≤ tokamakEllipticSymbol B p α y ξ ∧
        tokamakEllipticSymbol B p α y ξ ≤ 3*(ξ ⬝ᵥ ξ)/2) →
      TokamakLocalAbsorbedEstimate (tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α))
        (corrected (K a o) B p) x O) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ closure Ω, grad ψ x = 0 → ∀ y : V,
      (y-x) ⬝ᵥ (y-x) ≤ ε^2 → y ∈ Ω ∧ variation (K a o) B y = 0 := by
  obtain ⟨α,axis⟩ := strongQS_axis_fourth_order_inequality ho he hq
  apply strongQS_tube_of_weighted_carleman_bounds ho he hq
  intro x hx hc
  obtain ⟨ha,O,K₀,op,mark,inside,hK,_,sm,ell⟩ := axis x hx hc
  obtain ⟨r₁,r,c,A,b,h₁,gap,sub,hc',hn,hb,cofinal⟩ := est α x hx hc ha O K₀ op mark inside hK sm ell
  obtain ⟨C,nn,remove⟩ := strongQS_axis_remove_physical_cutoffs ho he hq an rp circle hx hc op mark inside _
    (fun j k => sm (.second j k)) h₁ gap sub hn b hb
  refine ⟨r₁,r,c,C,h₁,gap,hc',nn,?_,?_⟩
  · intro y hy
    apply inside (sub _)
    rw [mem_closedBall,dist_eq_norm]
    have hy' : cartLength (y-x) < r₁ := hy
    exact (physical_norm_bounds _).1.trans (by linarith)
  · intro M
    obtain ⟨τ,large,H,meas,mono,wh,weight,cut⟩ := cofinal M
    exact ⟨τ,large,H (-Real.log r₁),H (-Real.log r),weight,remove τ H meas mono wh cut⟩


/-- Smooth, compactly supported scalar tests with support inside the specified
punctured physical Euclidean ball. -/
def TokamakPuncturedTest (x : V) (R : ℝ) (f : Scalar) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ {y | 0 < cartLength (y-x) ∧ cartLength (y-x) < R}

/-- The actual localized component belongs to the full scalar test class,
although the original field is only assumed smooth on its physical patch. -/
theorem tokamak_double_test_admissible {O : Set V} (op : IsOpen O) {f : Scalar} (sf : ContDiffOn ℝ ∞ f O)
    (x : V) {r ρ R : ℝ} (hp : 0<ρ) (hr : 0<r) (hR : 2*r < R) (ball : closedBall x (2*r) ⊆ O) :
    TokamakPuncturedTest x R (tokamakDoubleTest x r ρ f) ∧
    tsupport (tokamakDoubleTest x r ρ f) ⊆ {y | ρ ≤ cartLength (y-x) ∧ cartLength (y-x) ≤ 2*r} := by
  let g := tokamakDoubleTest x r ρ f
  let S := {y : V | ρ ≤ cartLength (y-x) ∧ cartLength (y-x) ≤ 2*r}
  have closed : IsClosed S := (isClosed_le continuous_const (length_shift x)).inter (isClosed_le (length_shift x) continuous_const)
  have support : Function.support g ⊆ S := by
    intro y hy
    constructor
    · by_contra! lo
      exact hy (by simp [g,tokamakDoubleTest,tokamakAnnularCut,((tokamak_radial_cutoff_values x hp).2 y).2.2.1 lo.le])
    · by_contra! hi
      exact hy (by simp [g,tokamakDoubleTest,((tokamak_radial_cutoff_values x hr).2 y).2.2.2 hi.le])
  have ts : tsupport g ⊆ S := closure_minimal support closed
  have sub : S ⊆ closedBall x (2*r) := fun y hy => by
    rw [mem_closedBall,dist_eq_norm]
    exact (physical_norm_bounds _).1.trans hy.2
  have smooth : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases h : y ∈ O
    · exact (((tokamak_radial_cutoff_values x hr).1.contDiffAt.mul (cut_regular true x hp).1.contDiffAt).mul
        (sf.contDiffAt (op.mem_nhds h)))
    · have outside : y ∉ S := fun hs => h (ball (sub hs))
      apply contDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0:ℝ))
      filter_upwards [closed.isOpen_compl.mem_nhds outside] with z hz
      by_contra nz
      exact hz (support nz)
  exact ⟨⟨smooth,HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (2*r)) (support.trans sub),
    fun y hy => ⟨hp.trans_le (ts hy).1,(ts hy).2.trans_lt hR⟩⟩,ts⟩

/-- An L² majorization by the zeroth derivative layers of the actual three
double tests, on an interior ball. -/
theorem tokamak_double_test_zeroth_layers {O : Set V} {U : Field} (su : ContinuousOn U O)
    {x : V} {r₁ r ρ τ : ℝ} (h₁ : 0<r₁) (small : r₁ ≤ 1) (gap : r₁ ≤ r) (hp : 0<ρ)
    (sub : tokamakEuclideanBall x r₁ ⊆ O) (H : ℝ → ℝ)
    (mono : MonotoneOn H (Ici (-Real.log r₁)))
    (convex : ∀ s ≥ -Real.log r₁, 0 ≤ deriv (deriv H) s) :
    let rad := fun y : V => cartLength (y-x)
    let test := fun i => tokamakDoubleTest x r ρ (fun z => U z i)
    ENNReal.ofReal (τ^2 * Real.exp (H (-Real.log r₁))) *
      eLpNorm (tokamakDoubleTest x r ρ (fun y => cartLength (U y))) 2 (volume.restrict (tokamakEuclideanBall x r₁))
    ≤ ENNReal.ofReal 3 * ∑ i : Fin 3, eLpNorm (tokamakCarlemanLayer τ
        (tokamakLogWeight H rad) (tokamakLogWeight (deriv (deriv H)) rad) rad (test i) 0) 2 volume := by
  intro rad test
  let D := tokamakEuclideanBall x r₁
  let μ := volume.restrict D
  let F := tokamakDoubleTest x r ρ (fun y => cartLength (U y))
  let a := τ^2 * Real.exp (H (-Real.log r₁))
  let c := fun y => tokamakRadialCutoff x r y * tokamakAnnularCut true x ρ y
  let e := fun (i : Fin 3) => tokamakCarlemanLayer τ (tokamakLogWeight H rad)
    (tokamakLogWeight (deriv (deriv H)) rad) rad (test i) 0
  have hA : 0 ≤ a := by dsimp [a]; positivity
  have hr := h₁.trans_le gap
  have cc (y : V) : 0 ≤ c y :=
    mul_nonneg (((tokamak_radial_cutoff_values x hr).2 y).1) (((cut_regular true x hp).2 y).1)
  have Dm := (open_ball x r₁).measurableSet
  have ccont : Continuous c := (tokamak_radial_cutoff_values x hr).1.continuous.mul (cut_regular true x hp).1.continuous
  let g := fun (i : Fin 3) y => |a * test i y|
  have ag (i : Fin 3) : AEStronglyMeasurable (g i) μ := by
    apply ContinuousOn.aestronglyMeasurable _ Dm
    apply ContinuousOn.abs
    exact continuousOn_const.mul (ccont.continuousOn.mul ((continuous_apply i).comp_continuousOn (su.mono sub)))
  have scalar (i : Fin 3) : eLpNorm (g i) 2 μ ≤ eLpNorm (e i) 2 volume := by
    apply (eLpNorm_mono_ae (g := e i) _).trans (eLpNorm_restrict_le _ 2 volume D)
    filter_upwards [ae_restrict_mem (μ := volume) Dm] with y hy
    have hy' : rad y < r₁ := hy
    have eqn : e i y = τ^2 * (1+deriv (deriv H) (-Real.log (rad y))) / (rad y)^4 *
        (Real.exp (H (-Real.log (rad y))) * |test i y|) := by
      change _ * (Real.exp _ * ‖iteratedFDeriv ℝ 0 (test i) y‖) = _
      rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]; rfl
    by_cases nz : 0 < rad y
    · have ord := neg_le_neg (Real.log_le_log nz hy'.le)
      have hh := convex _ ord
      have logbound := Real.exp_le_exp.mpr (mono (show -Real.log r₁ ∈ Ici (-Real.log r₁) from Set.left_mem_Ici) ord ord)
      have sq : τ^2 ≤ τ^2*(1+deriv (deriv H) (-Real.log (rad y))) / (rad y)^4 := by
        apply (le_div_iff₀ (pow_pos nz _)).mpr
        exact mul_le_mul_of_nonneg_left ((pow_le_one₀ nz.le (hy'.le.trans small)).trans (by linarith)) (sq_nonneg _)
      have gain := mul_le_mul sq logbound (Real.exp_pos _).le ((sq_nonneg _).trans sq)
      change ‖|a * test i y|‖ ≤ ‖e i y‖
      rw [Real.norm_eq_abs,abs_abs,abs_mul,abs_of_nonneg hA,Real.norm_eq_abs,eqn]
      exact (mul_le_mul_of_nonneg_right gain (abs_nonneg _)).trans
        (by rw [mul_assoc]; exact le_abs_self _)
    · have cut : c y = 0 := by
        have close : cartLength (y-x) ≤ ρ := (le_of_not_gt nz).trans hp.le
        simp [c,tokamakAnnularCut,((tokamak_radial_cutoff_values x hp).2 y).2.2.1 close]
      have zero : test i y = 0 := by change c y * U y i = 0; rw [cut,zero_mul]
      simp [g,zero]
  have shape (v : V) : cartLength v ≤ 3*∑ i : Fin 3, |v i| := by
    apply (physical_norm_bounds v).2.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (pi_norm_le_iff_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)).mpr fun i =>
      single_le_sum (fun j _ => abs_nonneg (v j)) (mem_univ i)
  have sumg : eLpNorm (fun y => ∑ i : Fin 3, g i y) 2 μ ≤ ∑ i : Fin 3, eLpNorm (e i) 2 volume := by
    change eLpNorm (∑ i : Fin 3, g i) 2 μ ≤ _
    exact (eLpNorm_sum_le (fun i _ => ag i) (by norm_num)).trans (sum_le_sum fun i _ => scalar i)
  have point (y : V) : ‖a * F y‖ ≤ 3*‖∑ i : Fin 3, g i y‖ := by
    have size := mul_le_mul_of_nonneg_left (shape (U y)) (mul_nonneg hA (cc y))
    have gs (i : Fin 3) : g i y = (a*c y) * |U y i| := by
      change |a * (c y * U y i)| = _
      rw [← mul_assoc,abs_mul,abs_of_nonneg (mul_nonneg hA (cc y))]
    change ‖a * (c y * cartLength (U y))‖ ≤ _
    have pa : 0 ≤ a * (c y * cartLength (U y)) := mul_nonneg hA (mul_nonneg (cc y) (Real.sqrt_nonneg _))
    have pg : 0 ≤ ∑ i : Fin 3, g i y := sum_nonneg fun i _ => abs_nonneg _
    rw [Real.norm_of_nonneg pa,Real.norm_of_nonneg pg]
    simp_rw [gs]
    rw [← mul_sum]
    nlinarith only [size]
  have base := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (p := (2:ℝ≥0∞)) (μ := μ) (ae_of_all _ point)
  have eqn := eLpNorm_const_smul a F (2 : ℝ≥0∞) μ
  rw [Real.enorm_eq_ofReal hA] at eqn
  change ENNReal.ofReal a * eLpNorm F 2 μ ≤ _
  rw [← eqn]
  exact base.trans (mul_le_mul_left' sumg _)


/-- Full scalar weighted inequality (Eq. 19) on all smooth punctured tests. -/
def TokamakScalarCarleman (L : Coefficients) (x : V) (R τ C : ℝ) (H : ℝ → ℝ) : Prop :=
  let rad := fun y : V => cartLength (y-x)
  let phase := tokamakLogWeight H rad
  let cv := tokamakLogWeight (deriv (deriv H)) rad
  ∀ f : Scalar, TokamakPuncturedTest x R f →
    (∑ j : Fin 5, eLpNorm (tokamakCarlemanLayer τ phase cv rad f j) 2 volume) ≤
      ENNReal.ofReal C * eLpNorm (tokamakCarlemanPrincipal (tokamakOuterOperator L none) phase f) 2 volume

private def ltwo (f : Scalar) := (eLpNorm f 2 volume).toReal

private theorem compact_lp {S : Set V} (compact : IsCompact S) {f : Scalar}
    (reg : ∀ y ∈ S, ContinuousAt f y) (zero : ∀ y ∉ S, f y = 0) : MemLp f 2 volume := by
  have smooth : Continuous f := continuous_iff_continuousAt.mpr fun y => by
    by_cases h : y ∈ S
    · exact reg y h
    · apply continuousAt_const.congr (f := fun _ => (0 : ℝ))
      filter_upwards [compact.isClosed.isOpen_compl.mem_nhds h] with z hz using (zero z hz).symm
  apply smooth.memLp_of_hasCompactSupport
  exact HasCompactSupport.of_support_subset_isCompact compact (fun y hy => not_not.mp fun e => hy (zero y e))

private theorem sum_norm_majorant {ι : Type} [Fintype ι] {f : Scalar}
    (g : ι → Scalar) (mg : ∀ i, MemLp (g i) 2 volume)
    (h : ∀ y, |f y| ≤ ∑ i, |g i y|) : ltwo f ≤ ∑ i, ltwo (g i) := by
  classical
  let v := fun i (y : V) => |g i y|
  have mv (i : ι) : MemLp (v i) 2 volume := (mg i).norm
  have n (i : ι) : ltwo (v i) = ltwo (g i) := congrArg ENNReal.toReal (eLpNorm_norm (g i))
  have major : eLpNorm f 2 volume ≤ eLpNorm (∑ i : ι, v i) 2 volume := eLpNorm_mono_real fun y => by
    simpa only [sum_apply,Real.norm_eq_abs,v] using h y
  have cap := major.trans (eLpNorm_sum_le (fun i _ => (mv i).1) (by norm_num))
  have realBound := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun i _ => (mv i).2.ne)) cap
  rw [ENNReal.toReal_sum (fun i _ => (mv i).2.ne)] at realBound
  change ltwo f ≤ ∑ i : ι, ltwo (v i) at realBound
  simpa only [n] using realBound

private theorem ltwo_scale (a : ℝ) (ha : 0 ≤ a) (f : Scalar) :
    ltwo (fun y => a*f y) = a*ltwo f := by
  unfold ltwo
  change (eLpNorm (a • f) 2 volume).toReal = _
  rw [eLpNorm_const_smul,Real.enorm_eq_ofReal ha,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha]

private theorem mass_comm (L : Coefficients) (u : Input 3) (x : V) {r ρ : ℝ}
    (hr : 0<r) (hp : 0<ρ) {K : ℝ} (hK : 0 ≤ K) (y : V) (i : Fin 3)
    (pde : |tokamakOuterOperator L none (u i) y| ≤ K*jetMass 3 u y) :
    let F := fun k => tokamakDoubleTest x r ρ (u k)
    let E := fun k t => tokamakDoubleCommutator L x r ρ t (u k) y
    |tokamakOuterOperator L none (F i) y| ≤ K*jetMass 3 F y +
      (1+K)*∑ k : Fin 3, ∑ t : Option (Word 3), |E k t| := by
  intro F E
  let c := tokamakRadialCutoff x r y * tokamakAnnularCut true x ρ y
  have hn : 0 ≤ c := mul_nonneg (((tokamak_radial_cutoff_values x hr).2 y).1) (((cut_regular true x hp).2 y).1)
  have cm (k : Fin 3) (w : Word 3) : c*|wordDerivative 3 w (u k) y| ≤ |wordDerivative 3 w (F k) y| + |E k (some w)| := by
    have eqn : wordDerivative 3 w (F k) y - E k (some w) = c*wordDerivative 3 w (u k) y := by
      change wordDerivative 3 w (F k) y - (wordDerivative 3 w (F k) y - c*wordDerivative 3 w (u k) y) = _
      ring
    have le := abs_sub (wordDerivative 3 w (F k) y) (E k (some w))
    rwa [eqn,abs_mul,abs_of_nonneg hn] at le
  have cjets : c*jetMass 3 u y ≤ jetMass 3 F y + ∑ k : Fin 3, ∑ w : Word 3, |E k (some w)| := by
    simpa only [jetMass,mul_sum,sum_add_distrib] using sum_le_sum (s := univ) (fun k _ => sum_le_sum (s := univ) fun w _ => cm k w)
  let total := ∑ k : Fin 3, ∑ t : Option (Word 3), |E k t|
  have each (k : Fin 3) := (single_le_sum (f := fun j : Fin 3 => ∑ t : Option (Word 3), |E j t|)
    (fun j _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ k))
  have zero : |E i none| ≤ total := (single_le_sum (f := fun t : Option (Word 3) => |E i t|)
    (fun _ _ => abs_nonneg _) (mem_univ none)).trans (each i)
  have lower : (∑ k : Fin 3, ∑ w : Word 3, |E k (some w)|) ≤ total := sum_le_sum fun k _ => by
    rw [Fintype.sum_option]; linarith [abs_nonneg (E k none)]
  have eqn : tokamakOuterOperator L none (F i) y = E i none + c * tokamakOuterOperator L none (u i) y := by
    change tokamakOuterOperator L none (F i) y = (tokamakOuterOperator L none (F i) y - c * tokamakOuterOperator L none (u i) y) + _
    ring
  have principal := abs_add_le (E i none) (c*tokamakOuterOperator L none (u i) y)
  rw [← eqn,abs_mul,abs_of_nonneg hn] at principal
  have hpde := mul_le_mul_of_nonneg_left pde hn
  rw [mul_left_comm] at hpde
  have bound := mul_le_mul_of_nonneg_left (cjets.trans (add_le_add_left lower _)) hK
  change _ ≤ K*jetMass 3 F y+(1+K)*total
  linarith only [principal,zero,hpde,bound]

private theorem card_word : Fintype.card (Word 3) = 40 := by
  have recur (n : ℕ) : Fintype.card (Word (n+1)) = 1+3*Fintype.card (Word n) := by
    change Fintype.card (Unit ⊕ (Fin 3 × Word n)) = _
    simp
  have base : Fintype.card (Word 0) = 1 := by decide
  rw [recur 2,recur 1,recur 0,base]

private theorem jet_layer {x : V} {r R τ C K : ℝ} (hp : 0<r) (hR : r≤R) (hτ : 1≤τ)
    (hc : 0<C) (hK : 0≤K) {h : ℝ} (convex : 0≤h) (third : 4*C*(120*K)*τ*r ≤ 1+h)
    (cap : ∀ j : Fin 3, 4*C*(120*K)*R^(4-j.val) ≤ 1) (F : Input 3) (s : ∀ i, ContDiff ℝ ∞ (F i)) (H : ℝ) :
    12*C*K*(Real.exp H*jetMass 3 F x) ≤ ∑ i : Fin 3, ∑ j : Fin 5,
      |tokamakCarlemanWeight τ h r j * (Real.exp H * ‖iteratedFDeriv ℝ j.val (F i) x‖)| := by
  let layer := fun (i : Fin 3) (j : Fin 5) =>
    |tokamakCarlemanWeight τ h r j * (Real.exp H * ‖iteratedFDeriv ℝ j.val (F i) x‖)|
  have word (i : Fin 3) (w : Word 3) : (12*C*K)*(Real.exp H * |wordDerivative 3 w (F i) x|) ≤
      (∑ j : Fin 5, layer i j)/40 := by
    obtain ⟨n,hn,der⟩ := word_order isOpen_univ (s i).contDiffOn (mem_univ x) 3 w
    have dn := der 0
    simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at dn
    rw [show (0:ℕ)+n=n by omega] at dn
    let j : Fin 4 := ⟨n,by omega⟩
    have wt := tokamak_carleman_weight_dominates (K := fun _ => 120*K) hτ hp hR convex hc.le
      (fun _ => by positivity) cap third j
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<40)).mpr
    have cmp := mul_le_mul wt (mul_le_mul_of_nonneg_left dn (Real.exp_pos H).le)
      (mul_nonneg (Real.exp_pos H).le (abs_nonneg _)) (by linarith [show 0 ≤ 4*C*(120*K) by positivity])
    have sum := single_le_sum (f := fun z : Fin 5 => layer i z) (fun _ _ => abs_nonneg _) (mem_univ j.castSucc)
    apply le_trans _ sum
    change _ ≤ |tokamakCarlemanWeight τ h r j.castSucc * (Real.exp H * ‖iteratedFDeriv ℝ n (F i) x‖)|
    apply le_trans _ (le_abs_self _)
    convert cmp using 1
    ring
  have totals := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) fun w _ => word i w)
  simp only [sum_const,card_univ,card_word,nsmul_eq_mul,Nat.cast_ofNat] at totals
  simpa only [jetMass,mul_sum,show ∀ a : ℝ, 40*(a/40)=a by intro a; ring,layer] using totals

private theorem weight_cont {rad cv : Scalar} {τ : ℝ} {y : V} (sr : ContinuousAt rad y)
    (sc : ContinuousAt cv y) (hr : 0<rad y) (ht : 0<τ) (j : Fin 5) :
    ContinuousAt (fun z => tokamakCarlemanWeight τ (cv z) (rad z) j) y := by
  fin_cases j
  · exact (continuousAt_const.mul (continuousAt_const.add sc)).div (sr.pow 4) (pow_ne_zero _ hr.ne')
  · exact (continuousAt_const.mul (continuousAt_const.add sc)).div (sr.pow 3) (pow_ne_zero _ hr.ne')
  · exact (continuousAt_const.add sc).div (sr.pow 2) (pow_ne_zero _ hr.ne')
  · exact (continuousAt_const.add sc).div (continuousAt_const.mul sr) (mul_ne_zero ht.ne' hr.ne')
  · exact (continuousAt_const.add sc).div_const _

private theorem absorbed_for_radius {O : Set V} (op : IsOpen O) (L : Coefficients)
    (sl : ∀ j k, ContDiffOn ℝ ∞ (L (.second j k)) O) (x : V) {r ρ R τ C K : ℝ}
    (hr : 0<r) (hp : 0<ρ) (hR : 2*r<R) (ball : closedBall x (2*r) ⊆ O)
    (hc : 0<C) (hτ : 1≤τ) (hK : 0≤K)
    (cap : ∀ j : Fin 3, 4*C*(120*K)*R^(4-j.val) ≤ 1)
    (H : ℝ → ℝ) (sH : Continuous H) (scv : Continuous (deriv (deriv H)))
    (curvature : ∀ z : ℝ, 0 < z → z ≤ 2*r →
      0 ≤ deriv (deriv H) (-Real.log z) ∧ 4*C*(120*K)*τ*z ≤ 1+deriv (deriv H) (-Real.log z))
    (eq19 : TokamakScalarCarleman L x R τ C H) (u : Input 3) (su : ∀ i, ContDiffOn ℝ ∞ (u i) O)
    (pde : ∀ y ∈ O, ∀ i : Fin 3, |tokamakOuterOperator L none (u i) y| ≤ K*jetMass 3 u y) :
    let F := fun i => tokamakDoubleTest x r ρ (u i)
    let rad := fun y : V => cartLength (y-x)
    let E := fun i t => tokamakDoubleCommutator L x r ρ t (u i)
    (∑ i : Fin 3, ∑ j : Fin 5, eLpNorm (tokamakCarlemanLayer τ (tokamakLogWeight H rad)
        (tokamakLogWeight (deriv (deriv H)) rad) rad (F i) j) 2 volume) ≤
      ENNReal.ofReal (4*C*(1+K)) * tokamakCutoffErrorMass x H (fun _ _ => 1) E := by
  intro F rad E
  let c := fun z => tokamakRadialCutoff x r z * tokamakAnnularCut true x ρ z
  let S := {y : V | ρ ≤ rad y ∧ rad y ≤ 2*r}
  let phase := tokamakLogWeight H rad
  let cv := tokamakLogWeight (deriv (deriv H)) rad
  let P := tokamakOuterOperator L none
  let pf := fun i => tokamakCarlemanPrincipal P phase (F i)
  let layer := fun i j => tokamakCarlemanLayer τ phase cv rad (F i) j
  let err := fun i t y => Real.exp (phase y) * E i t y
  let sumL := ∑ i : Fin 3, ∑ j : Fin 5, ltwo (layer i j)
  let sumE := ∑ i : Fin 3, ∑ t : Option (Word 3), ltwo (err i t)
  have rd := length_shift x
  have closed : IsClosed S := (isClosed_le continuous_const rd).inter (isClosed_le rd continuous_const)
  have sub : S ⊆ closedBall x (2*r) := fun y h => by
    rw [mem_closedBall,dist_eq_norm]; exact (physical_norm_bounds _).1.trans h.2
  have compact := (isCompact_closedBall x (2*r)).of_isClosed_subset closed sub
  have admiss (i : Fin 3) := tokamak_double_test_admissible op (su i) x hp hr hR ball
  have cs : ContDiff ℝ ∞ c := (tokamak_radial_cutoff_values x hr).1.mul (cut_regular true x hp).1
  have Fs (i : Fin 3) : ContDiff ℝ ∞ (F i) := (admiss i).1.1
  have ts (i : Fin 3) : tsupport (F i) ⊆ S := (admiss i).2
  have positive {y : V} (hy : y ∈ S) : 0 < rad y := hp.trans_le hy.1
  have ph {y : V} (hy : y ∈ S) : ContinuousAt phase y :=
    sH.continuousAt.comp ((rd.continuousAt.log (positive hy).ne').neg)
  have cz {y : V} (hy : y ∉ S) : c y = 0 := by
    by_cases h : ρ ≤ rad y
    · have h' : 2*r ≤ rad y := le_of_not_ge (fun h' => hy ⟨h,h'⟩)
      simp [c,((tokamak_radial_cutoff_values x hr).2 y).2.2.2 h']
    · simp [c,tokamakAnnularCut,((tokamak_radial_cutoff_values x hp).2 y).2.2.1 (le_of_not_ge h)]
  have Oz (i : Fin 3) (t : Option (Word 3)) {y : V} (hy : y ∉ S) : tokamakOuterOperator L t (F i) y = 0 := by
    have germ := not_mem_tsupport_iff_eventuallyEq.mp (fun h => hy (ts i h))
    rw [operator_germ germ L t,operator_zero]; rfl
  have ez (i : Fin 3) (t : Option (Word 3)) {y : V} (hy : y ∉ S) : err i t y = 0 := by
    change Real.exp _ * (tokamakOuterOperator L t (F i) y - c y * _) = 0
    rw [Oz i t hy,cz hy,zero_mul,sub_zero,mul_zero]
  have ml (i : Fin 3) (j : Fin 5) : MemLp (layer i j) 2 volume := by
    apply compact_lp compact
    · intro y hy
      have cc : ContinuousAt cv y := scv.continuousAt.comp ((rd.continuousAt.log (positive hy).ne').neg)
      have weight := weight_cont rd.continuousAt cc (positive hy) (zero_lt_one.trans_le hτ) j
      have jets := (Fs i).continuous_iteratedFDeriv (show (j.val : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        from WithTop.coe_le_coe.mpr le_top)
      exact weight.mul ((ph hy).rexp.mul (jets.continuousAt.norm))
    · intro y hy
      have vanish : iteratedFDeriv ℝ j.val (F i) y = 0 := not_not.mp fun h =>
        hy (ts i (support_iteratedFDeriv_subset j.val h))
      simp [layer,tokamakCarlemanLayer,tokamakCarlemanDerivative,vanish]
  have me (i : Fin 3) (t : Option (Word 3)) : MemLp (err i t) 2 volume := by
    apply compact_lp compact _ (fun _ h => ez i t h)
    intro y hy
    have mem := op.mem_nhds (ball (sub hy))
    exact (ph hy).rexp.mul (((operator_smooth op L sl (Fs i).contDiffOn t).contDiffAt mem).continuousAt.sub
      (cs.continuous.continuousAt.mul ((operator_smooth op L sl (su i) t).contDiffAt mem).continuousAt))
  let scale := 12*C*(1+K)
  have sc0 : 0 ≤ scale := by dsimp [scale]; positivity
  let J := (Fin 3 × Fin 5) ⊕ (Fin 3 × Option (Word 3))
  let all : J → Scalar := Sum.elim (fun v => layer v.1 v.2) (fun v y => scale * err v.1 v.2 y)
  have ma (j : J) : MemLp (all j) 2 volume := by
    rcases j with j | j
    · exact ml j.1 j.2
    · exact (me j.1 j.2).const_mul scale
  have each (i : Fin 3) : (12*C)*ltwo (pf i) ≤ sumL + scale*sumE := by
    rw [← ltwo_scale (12*C) (by positivity)]
    have bound := sum_norm_majorant (f := fun y => (12*C)*pf i y) all ma
    have point (y : V) : |(12*C)*pf i y| ≤ ∑ k : J, |all k y| := by
      rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
      change _ ≤ (∑ i : Fin 3, ∑ j : Fin 5, |layer i j y|) + ∑ k : Fin 3, ∑ t : Option (Word 3), |scale*err k t y|
      by_cases hy : y ∈ S
      · obtain ⟨convex,third⟩ := curvature (rad y) (positive hy) hy.2
        have jl := jet_layer (x := y) (positive hy) (hy.2.trans hR.le) hτ hc hK convex third cap F Fs (phase y)
        have loc := mass_comm L u x hr hp hK y i (pde y (ball (sub hy)) i)
        have mult := mul_le_mul_of_nonneg_left loc (show 0 ≤ 12*C*Real.exp (phase y) by positivity)
        have flip (k : Fin 3) (t : Option (Word 3)) :
            |scale * err k t y| = (scale * Real.exp (phase y)) * |E k t y| := by
          change |scale * (Real.exp _ * _)| = _
          rw [← mul_assoc,abs_mul,abs_of_nonneg (mul_nonneg sc0 (Real.exp_pos _).le)]
        simp_rw [flip]
        simp only [← mul_sum]
        change |(12*C)*(Real.exp (phase y)*P (F i) y)| ≤ _
        rw [abs_mul,abs_of_nonneg (by positivity : 0≤12*C),abs_mul,abs_of_pos (Real.exp_pos _)]
        change 12*C*K*(Real.exp (phase y)*jetMass 3 F y) ≤ ∑ i : Fin 3, ∑ j : Fin 5, |layer i j y| at jl
        change (12*C*Real.exp (phase y))*|P (F i) y| ≤
          (12*C*Real.exp (phase y))*(K * jetMass 3 F y + (1+K)*∑ k : Fin 3, ∑ t : Option (Word 3), |E k t y|) at mult
        dsimp only [scale]
        nlinarith only [jl,mult]
      · have zp : pf i y = 0 := by change Real.exp _ * tokamakOuterOperator L none (F i) y = 0; rw [Oz i none hy,mul_zero]
        rw [zp,mul_zero,abs_zero]
        positivity
    have finished := bound point
    simp only [J,Fintype.sum_sum_type,Fintype.sum_prod_type,all,Sum.elim_inl,Sum.elim_inr,ltwo_scale scale sc0] at finished
    simpa only [sumL,sumE,mul_sum] using finished
  have scalarReal (i : Fin 3) : (∑ j : Fin 5, ltwo (layer i j)) ≤ C*ltwo (pf i) := by
    have mp : MemLp (pf i) 2 volume := by
      apply compact_lp compact
      · intro y hy
        exact (ph hy).rexp.mul (((operator_smooth op L sl (Fs i).contDiffOn none).contDiffAt
          (op.mem_nhds (ball (sub hy)))).continuousAt)
      · intro y hy
        change Real.exp _ * tokamakOuterOperator L none (F i) y = 0
        rw [Oz i none hy,mul_zero]
    have ext := eq19 (F i) (admiss i).1
    change (∑ j : Fin 5, eLpNorm (layer i j) 2 volume) ≤ ENNReal.ofReal C * eLpNorm (pf i) 2 volume at ext
    have realBound := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top mp.2.ne) ext
    simpa only [ltwo,ENNReal.toReal_sum (fun j _ => (ml i j).2.ne),ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le] using realBound
  have eq := sum_le_sum (s := univ) fun i _ => scalarReal i
  change sumL ≤ ∑ i : Fin 3, C * ltwo (pf i) at eq
  have tot := sum_le_sum (s := univ) fun i _ => each i
  rw [← mul_sum] at eq tot
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at tot
  have final : sumL ≤ 4*C*(1+K)*sumE := by dsimp only [scale] at tot; nlinarith only [eq,tot]
  have enn {β : Type} [Fintype β] (g : Fin 3 → β → Scalar) (hg : ∀ i j, MemLp (g i j) 2 volume) :
      ENNReal.ofReal (∑ i : Fin 3, ∑ j : β, ltwo (g i j)) = ∑ i : Fin 3, ∑ j : β, eLpNorm (g i j) 2 volume := by
    have nn (i : Fin 3) (j : β) : 0 ≤ ltwo (g i j) := ENNReal.toReal_nonneg
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sum_nonneg fun j _ => nn i j)]
    apply sum_congr rfl
    intro i _
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => nn i j)]
    exact sum_congr rfl fun j _ => ENNReal.ofReal_toReal (hg i j).2.ne
  have answer := ENNReal.ofReal_le_ofReal final
  rw [enn layer ml,ENNReal.ofReal_mul (by positivity : 0≤4*C*(1+K)),enn err me] at answer
  simpa only [tokamakCutoffErrorMass,ENNReal.ofReal_one,one_mul] using answer

/-- A fixed scalar Eq. 19 constant, two physical cutoff radii and cofinal
parameters with the same profile in every component. Besides the scalar
estimate the conditions are explicit inequalities on radii and weights;
they do not involve the unknown field or cutoff residuals. -/
def TokamakScalarEstimateOnPatch (L : Coefficients) (K : ℝ) (x : V) (O : Set V) : Prop :=
  ∃ r₁ r R c C : ℝ, 0<r₁ ∧ r₁≤1 ∧ r₁<r ∧ 2*r<R ∧ closedBall x (2*r) ⊆ O ∧ 0<c ∧ 0<C ∧
    (∀ j : Fin 3, 4*C*(120*K)*R^(4-j.val) ≤ 1) ∧
    ∀ M : ℝ, ∃ τ ≥ M, 1 ≤ τ ∧ ∃ H : ℝ → ℝ,
      Continuous H ∧ Continuous (deriv (deriv H)) ∧ MonotoneOn H (Ici (-Real.log (2*r))) ∧
      (∃ (m : ℕ) (A s₀ : ℝ), ∀ s ≥ s₀, H s ≤ A + (m:ℝ)*s) ∧
      (∀ z : ℝ, 0 < z → z ≤ 2*r →
        0 ≤ deriv (deriv H) (-Real.log z) ∧ 4*C*(120*K)*τ*z ≤ 1+deriv (deriv H) (-Real.log z)) ∧
      c*τ*Real.log (r/r₁) ≤ H (-Real.log r₁) - H (-Real.log r) ∧
      TokamakScalarCarleman L x R τ C H

/-- From scalar Eq. 19 for every punctured test to the genuine absorbed
double-cutoff inequality on the given field. All support, fourth-order
localization, finite L² and three-component absorption steps are proved. -/
theorem tokamak_absorbed_of_scalar_carleman {O : Set V} (op : IsOpen O) (L : Coefficients)
    (sl : ∀ j k, ContDiffOn ℝ ∞ (L (.second j k)) O) (U : Field) (su : ContDiffOn ℝ ∞ U O)
    (x : V) {K : ℝ} (hK : 0 ≤ K) (pde : ∀ y ∈ O, ∀ i : Fin 3,
      |tokamakOuterOperator L none (fun z => U z i) y| ≤ K*jetMass 3 (fun k z => U z k) y)
    (hyp : TokamakScalarEstimateOnPatch L K x O) : TokamakLocalAbsorbedEstimate L U x O := by
  obtain ⟨r₁,r,R,c,C,h₁,small,gap,hR,ball,hc,hC,cap,cofinal⟩ := hyp
  have hr := h₁.trans gap
  have A : 0 ≤ 12*C*(1+K) := by positivity
  refine ⟨r₁,r,c,12*C*(1+K),fun _ _ => 1,h₁,gap,ball,hc,A,by intros; norm_num,?_⟩
  intro M
  obtain ⟨τ,large,hτ,H,sH,scv,mono,⟨m,A₀,s₀,growth⟩,curv,phaseGap,eq19⟩ := cofinal M
  have inc : -Real.log (2*r) ≤ -Real.log r₁ := neg_le_neg (Real.log_le_log h₁ (by linarith))
  refine ⟨τ,large,H,sH.measurable,mono.mono (fun _ hz => hz.1),
    tokamak_log_affine_inner_weight x H m A₀ s₀ growth,phaseGap,?_⟩
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hp : 0<ρ := hρ
  have sub : tokamakEuclideanBall x r₁ ⊆ O := by
    intro y hy
    apply ball
    rw [mem_closedBall,dist_eq_norm]
    have s : cartLength (y-x)<r₁ := hy
    exact (physical_norm_bounds _).1.trans (by linarith)
  have convex (s : ℝ) (ord : -Real.log r₁ ≤ s) : 0≤deriv (deriv H) s := by
    have rd : Real.exp (-s) ≤ 2*r := (Real.le_log_iff_exp_le (by linarith : 0<2*r)).mp (by linarith)
    simpa only [Real.log_exp,neg_neg] using (curv (Real.exp (-s)) (Real.exp_pos _) rd).1
  have zero := tokamak_double_test_zeroth_layers su.continuousOn h₁ small gap.le hp sub H
    (mono.mono (Ici_subset_Ici.mpr inc)) convex (τ := τ)
  let u : Input 3 := fun k z => U z k
  have ss (i : Fin 3) : ContDiffOn ℝ ∞ (u i) O :=
    (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).contDiff.comp_contDiffOn su
  have full := absorbed_for_radius op L sl x hr hp hR ball hC hτ hK cap H sH scv curv eq19 u ss pde
  let rad := fun y : V => cartLength (y-x)
  let test := fun i => tokamakDoubleTest x r ρ (u i)
  let layers := fun i j => eLpNorm (tokamakCarlemanLayer τ (tokamakLogWeight H rad)
        (tokamakLogWeight (deriv (deriv H)) rad) rad (test i) j) 2 volume
  have chooseLayer : (∑ i : Fin 3, layers i 0) ≤ ∑ i : Fin 3, ∑ j : Fin 5, layers i j :=
    sum_le_sum fun i _ => single_le_sum (fun _ _ => zero_le _) (mem_univ (0:Fin 5))
  apply (zero.trans (mul_le_mul_left' (chooseLayer.trans full) _)).trans_eq
  rw [← mul_assoc,← ENNReal.ofReal_mul (by norm_num : 0≤(3:ℝ))]
  congr 2
  ring

/-- A scalar Carleman estimate on the physical principal product, valid for
all punctured tests and cofinal weights satisfying the explicitly stated
bounds, implies the full smooth magnetic-axis tube of the original problem. -/
theorem strongQS_tube_of_scalar_carleman {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (an : a ≠ 0) (rp : 0<R₂)
    (circle : ∀ y : V, (y ∈ closure Ω ∧ grad ψ y = 0) ↔ a ⬝ᵥ (y-o) = 0 ∧ (y-o) ⬝ᵥ (y-o) = R₂)
    (scalar : ∀ α : Scalar, ∀ x ∈ closure Ω, grad ψ x = 0 → α x = 0 → ∀ (O : Set V) (K : ℝ),
      IsOpen O → x ∈ O → O ⊆ Ω → 0<K →
      (∀ t, ContDiffOn ℝ ∞ (tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α) t) O) →
      (∀ y ∈ O, TokamakFourthOrderBounds B p α y K ∧ ∀ ξ : V, (ξ ⬝ᵥ ξ)/2 ≤ tokamakEllipticSymbol B p α y ξ ∧
        tokamakEllipticSymbol B p α y ξ ≤ 3*(ξ ⬝ᵥ ξ)/2) →
      TokamakScalarEstimateOnPatch (tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α)) K x O) :
    ∃ ε : ℝ, 0<ε ∧ ∀ x ∈ closure Ω, grad ψ x = 0 → ∀ y : V,
      (y-x) ⬝ᵥ (y-x) ≤ ε^2 → y ∈ Ω ∧ variation (K a o) B y = 0 := by
  apply strongQS_tube_of_absorbed_double_cutoffs ho he hq an rp circle
  intro α x hx hc zero O K₀ op mark inside hK sl bound
  let U := corrected (K a o) B p
  let L := tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α)
  have su : ContDiffOn ℝ ∞ U O := fun y hy =>
    (tokamak_corrected_regular he (subset_closure (inside hy)) a o).1.contDiffWithinAt
  apply tokamak_absorbed_of_scalar_carleman op L (fun j k => sl (.second j k)) U su x hK.le _
    (scalar α x hx hc zero O K₀ op mark inside hK sl bound)
  intro y hy i
  rw [tokamak_outer_principal_component op su L i hy]
  exact ((bound y hy).1 a o i).2

#print axioms tokamak_double_test_admissible
#print axioms tokamak_double_test_zeroth_layers
#print axioms strongQS_axis_remove_physical_cutoffs
#print axioms strongQS_tube_of_absorbed_double_cutoffs
#print axioms tokamak_absorbed_of_scalar_carleman
#print axioms strongQS_tube_of_scalar_carleman
end QSR.Target
