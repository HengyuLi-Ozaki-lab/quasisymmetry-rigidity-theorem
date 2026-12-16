import QSR.TokamakRadialCutoff
import QSR.TokamakFourthOrderInequality

/-! The complete outer-cutoff commutators for the physical fourth-order
product and all ordered lower derivatives. Their common L² bound holds for
every weight increasing on the fixed logarithmic annulus. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.TokamakScalarCommutator
open QSR.TokamakOperatorBound Set Metric Filter MeasureTheory Finset
open scoped Topology ContDiff ENNReal
open private physical_norm_bounds from QSR.TokamakCutoffDecay
open private wordSmooth from QSR.TokamakOperatorBound
open private componentTrace componentTrace_correct from QSR.TokamakFourthOrderInequality

/-- The principal product P_G Δ and every ordered Cartesian derivative of
order at most three appearing in the physical fourth-order inequality. -/
def tokamakOuterOperator (L : Coefficients) : Option (Word 3) → Scalar → Scalar
  | none, f => tokamakPrincipalAction L (tokamakLaplacian f)
  | some w, f => wordDerivative 3 w f

/-- The signed commutator with the genuine outer cutoff. -/
def tokamakOuterCommutator (L : Coefficients) (x : V) (r : ℝ)
    (t : Option (Word 3)) (f : Scalar) (y : V) : ℝ :=
  tokamakOuterOperator L t (fun z => tokamakRadialCutoff x r z * f z) y -
    tokamakRadialCutoff x r y * tokamakOuterOperator L t f y

private theorem length_shift (x : V) : Continuous (fun y : V => cartLength (y-x)) :=
  (Real.continuous_sqrt.comp ((dotCLM.continuous.comp continuous_id).clm_apply continuous_id)).comp
    (continuous_id.sub continuous_const)

private theorem partial_germ {x : V} {f g : Scalar} (e : f =ᶠ[𝓝 x] g) (i : Fin 3) :
    cartesianPartial i f =ᶠ[𝓝 x] cartesianPartial i g := by
  filter_upwards [e.fderiv (𝕜 := ℝ)] with y h
  exact DFunLike.congr_fun h _

private theorem word_germ {x : V} {f g : Scalar} (e : f =ᶠ[𝓝 x] g) (n : ℕ) (w : Word n) :
    wordDerivative n w f =ᶠ[𝓝 x] wordDerivative n w g := by
  induction n with
  | zero => exact e
  | succ n ih =>
    rcases w with ⟨⟩ | ⟨i,w⟩
    · exact e
    · exact partial_germ (ih w) i

private theorem word_zero (n : ℕ) (w : Word n) : wordDerivative n w (0 : Scalar) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases w with ⟨⟩ | ⟨i,w⟩
    · rfl
    · change cartesianPartial i (wordDerivative n w 0) = 0
      rw [ih]
      ext y
      simp [cartesianPartial]

private theorem operator_germ {x : V} {f g : Scalar} (e : f =ᶠ[𝓝 x] g)
    (L : Coefficients) (t : Option (Word 3)) :
    tokamakOuterOperator L t f x = tokamakOuterOperator L t g x := by
  cases t with
  | some w => exact (word_germ e 3 w).self_of_nhds
  | none =>
    have lap : tokamakLaplacian f =ᶠ[𝓝 x] tokamakLaplacian g := by
      filter_upwards [(e.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)] with y h
      simp only [tokamakLaplacian,h]
    unfold tokamakOuterOperator tokamakPrincipalAction
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    exact congrArg (_ * ·) ((partial_germ (partial_germ lap k) j).self_of_nhds)

private theorem operator_zero (L : Coefficients) (t : Option (Word 3)) :
    tokamakOuterOperator L t 0 = 0 := by
  cases t with
  | some w => exact word_zero 3 w
  | none =>
    have lap0 : tokamakLaplacian (0 : Scalar) = 0 := by
      funext x
      simp [tokamakLaplacian,fderiv_zero]
    have partial0 (j : Fin 3) : cartesianPartial j (0 : Scalar) = 0 := by
      funext x
      simp [cartesianPartial]
    funext x
    simp [tokamakOuterOperator,tokamakPrincipalAction,lap0,derivative,partial0]

private theorem operator_smooth {O : Set V} (op : IsOpen O) (L : Coefficients)
    (sl : ∀ j k, ContDiffOn ℝ ∞ (L (.second j k)) O)
    {f : Scalar} (sf : ContDiffOn ℝ ∞ f O) (t : Option (Word 3)) :
    ContDiffOn ℝ ∞ (tokamakOuterOperator L t f) O := by
  cases t with
  | some w => exact wordSmooth op sf 3 w
  | none =>
    intro y hy
    have s := sf.contDiffAt (op.mem_nhds hy)
    have lap : ContDiffAt ℝ ∞ (tokamakLaplacian f) y := ContDiffAt.sum fun _ _ =>
      (((s.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).clm_apply contDiffAt_const
    apply ContDiffAt.contDiffWithinAt
    change ContDiffAt ℝ ∞ (fun z => ∑ j : Fin 3, ∑ k : Fin 3,
      L (.second j k) z * derivative (.second j k) (tokamakLaplacian f) z) y
    apply ContDiffAt.sum
    intro j _
    apply ContDiffAt.sum
    intro k _
    exact ((sl j k).contDiffAt (op.mem_nhds hy)).mul
      ((((lap.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).fderiv_right
        (m := ∞) (by simp)).clm_apply contDiffAt_const)

/-- Off the closed physical transition annulus, the cutoff has the constant
germ 0 or 1, so the entire signed commutator vanishes without expanding it. -/
theorem tokamak_outer_commutator_support (L : Coefficients) (x : V) {r : ℝ} (hr : 0 < r)
    (t : Option (Word 3)) (f : Scalar) {y : V} (active : tokamakOuterCommutator L x r t f y ≠ 0) :
    r ≤ cartLength (y-x) ∧ cartLength (y-x) ≤ 2*r := by
  let χ := tokamakRadialCutoff x r
  have cs := (tokamak_radial_cutoff_values x hr).2
  constructor
  · by_contra! h
    have near : χ =ᶠ[𝓝 y] fun _ => (1:ℝ) := by
      filter_upwards [(length_shift x).continuousAt.eventually_lt (continuousAt_const (y := r)) h] with z hz
      exact (cs z).2.2.1 hz.le
    have prod : (fun z => χ z * f z) =ᶠ[𝓝 y] f := by
      filter_upwards [near] with z hz
      rw [hz,one_mul]
    exact active (by change _ - χ y * _ = 0; rw [operator_germ prod L t,near.self_of_nhds,one_mul,sub_self])
  · by_contra! h
    have near : χ =ᶠ[𝓝 y] fun _ => (0:ℝ) := by
      filter_upwards [(continuousAt_const (y := 2*r)).eventually_lt (length_shift x).continuousAt h] with z hz
      exact (cs z).2.2.2 hz.le
    have prod : (fun z => χ z * f z) =ᶠ[𝓝 y] (0:Scalar) := by
      filter_upwards [near] with z hz
      simp [hz]
    exact active (by change _ - χ y * _ = 0; rw [operator_germ prod L t,operator_zero,near.self_of_nhds]; simp)

private theorem one_outer_bound {O : Set V} (op : IsOpen O) (L : Coefficients)
    (sl : ∀ j k, ContDiffOn ℝ ∞ (L (.second j k)) O)
    (x : V) {r : ℝ} (hr : 0 < r) (inside : closedBall x (2*r) ⊆ O)
    (t : Option (Word 3)) (f : Scalar) (sf : ContDiffOn ℝ ∞ f O) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ → ℝ, MonotoneOn H (Icc (-Real.log (2*r)) (-Real.log r)) →
      eLpNorm (fun y => Real.exp (H (-Real.log (cartLength (y-x)))) * tokamakOuterCommutator L x r t f y)
        2 volume ≤ ENNReal.ofReal (C * Real.exp (H (-Real.log r))) := by
  let G := tokamakOuterCommutator L x r t f
  let D := closedBall x (2*r)
  let μ : Measure V := volume.restrict D
  let M := (μ univ)^(2:ℝ≥0∞).toReal⁻¹
  have fin : M ≠ ∞ := by
    apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
    rw [Measure.restrict_apply_univ (s := D)]
    exact (isCompact_closedBall x (2*r)).measure_lt_top.ne
  have sm : ContDiffOn ℝ ∞ G O := by
    have sc := (tokamak_radial_cutoff_values x hr).1.contDiffOn (s := O)
    exact (operator_smooth op L sl (sc.mul sf) t).sub (sc.mul (operator_smooth op L sl sf t))
  obtain ⟨N,bnd⟩ := (isCompact_closedBall x (2*r)).exists_bound_of_continuousOn (sm.continuousOn.mono inside)
  let B := max N 0
  have hp : 0 ≤ B := le_max_right _ _
  refine ⟨M.toReal * B,mul_nonneg ENNReal.toReal_nonneg hp,?_⟩
  intro H mono
  let E := fun y => Real.exp (H (-Real.log (cartLength (y-x)))) * G y
  have sub : Function.support E ⊆ D := by
    intro y hy
    have nz : G y ≠ 0 := fun h => hy (by simp [E,h])
    rw [mem_closedBall,dist_eq_norm]
    exact (physical_norm_bounds _).1.trans (tokamak_outer_commutator_support L x hr t f nz).2
  change eLpNorm E 2 volume ≤ _
  rw [← eLpNorm_restrict_eq_of_support_subset sub]
  have bound : eLpNorm E 2 μ ≤ M * ENNReal.ofReal (B*Real.exp (H (-Real.log r))) := by
    apply eLpNorm_le_of_ae_bound
    apply Eventually.of_forall
    intro y
    by_cases h : G y = 0
    · simp only [E,h,mul_zero,norm_zero]
      positivity
    obtain ⟨lo,hi⟩ := tokamak_outer_commutator_support L x hr t f h
    have mem : y ∈ D := by
      rw [mem_closedBall, dist_eq_norm]
      exact (physical_norm_bounds _).1.trans hi
    have left := Real.log_le_log (hr.trans_le lo) hi
    have right := Real.log_le_log hr lo
    have mon := mono (show -Real.log (cartLength (y-x)) ∈ Icc (-Real.log (2*r)) (-Real.log r) from
      ⟨neg_le_neg left,neg_le_neg right⟩) (show -Real.log r ∈ Icc (-Real.log (2*r)) (-Real.log r) from
      ⟨neg_le_neg (Real.log_le_log hr (by linarith)),le_rfl⟩) (neg_le_neg right)
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),mul_comm B]
    exact mul_le_mul (Real.exp_le_exp.mpr mon) ((bnd y mem).trans (le_max_left _ _))
      (abs_nonneg _) (Real.exp_pos _).le
  refine bound.trans_eq ?_
  rw [mul_assoc,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal fin]

/-- For a measurable radial profile the actual weighted commutator defines
an element of physical L², including when the field is only smooth locally. -/
theorem tokamak_outer_commutator_memLp {O : Set V} (op : IsOpen O) (L : Coefficients)
    (sl : ∀ j k, ContDiffOn ℝ ∞ (L (.second j k)) O)
    (x : V) {r : ℝ} (hr : 0 < r) (inside : closedBall x (2*r) ⊆ O)
    (t : Option (Word 3)) (f : Scalar) (sf : ContDiffOn ℝ ∞ f O)
    (H : ℝ → ℝ) (meas : Measurable H) (mono : MonotoneOn H (Icc (-Real.log (2*r)) (-Real.log r))) :
    MemLp (fun y => Real.exp (H (-Real.log (cartLength (y-x)))) * tokamakOuterCommutator L x r t f y)
      2 volume := by
  let D := closedBall x (2*r)
  let G := tokamakOuterCommutator L x r t f
  have sc := (tokamak_radial_cutoff_values x hr).1.contDiffOn (s := O)
  have sm : ContDiffOn ℝ ∞ G O :=
    (operator_smooth op L sl (sc.mul sf) t).sub (sc.mul (operator_smooth op L sl sf t))
  have ind : D.indicator G = G := by
    funext y
    by_cases hy : y ∈ D
    · exact indicator_of_mem hy G
    · rw [indicator_of_not_mem hy]
      by_contra e
      apply hy
      rw [mem_closedBall,dist_eq_norm]
      exact (physical_norm_bounds _).1.trans (tokamak_outer_commutator_support L x hr t f (Ne.symm e)).2
  have ms : MeasurableSet D := isClosed_closedBall.measurableSet
  have ag : AEStronglyMeasurable G volume := by
    rw [← ind]
    exact (aestronglyMeasurable_indicator_iff ms).mpr ((sm.continuousOn.mono inside).aestronglyMeasurable ms)
  have weight : Measurable (fun y => Real.exp (H (-Real.log (cartLength (y-x))))) :=
    Real.continuous_exp.measurable.comp (meas.comp ((Real.measurable_log.comp (length_shift x).measurable).neg))
  obtain ⟨_,_,est⟩ := one_outer_bound op L sl x hr inside t f sf
  exact ⟨weight.aestronglyMeasurable.mul ag,(est H mono).trans_lt ENNReal.ofReal_lt_top⟩

/-- The entire finite sum of physical Lebesgue L² norms is bounded by one
constant chosen before the weight. This includes P and every lower derivative
commutator for all three components, with optional fixed lower coefficients. -/
theorem tokamak_outer_residual_L2 {O : Set V} (op : IsOpen O) (L : Coefficients)
    (sl : ∀ j k, ContDiffOn ℝ ∞ (L (.second j k)) O) (U : Field) (su : ContDiffOn ℝ ∞ U O)
    (x : V) {r : ℝ} (hr : 0 < r) (inside : closedBall x (2*r) ⊆ O)
    (b : Fin 3 → Option (Word 3) → ℝ) (hb : ∀ i t, 0 ≤ b i t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ → ℝ, MonotoneOn H (Icc (-Real.log (2*r)) (-Real.log r)) →
      (∑ i : Fin 3, ∑ t : Option (Word 3), ENNReal.ofReal (b i t) * eLpNorm (fun y =>
        Real.exp (H (-Real.log (cartLength (y-x)))) * tokamakOuterCommutator L x r t (fun z => U z i) y)
          2 volume) ≤ ENNReal.ofReal (C * Real.exp (H (-Real.log r))) := by
  classical
  have each (i : Fin 3) (t : Option (Word 3)) := one_outer_bound op L sl x hr inside t (fun z => U z i)
    ((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).contDiff.comp_contDiffOn su)
  choose A pos bound using each
  let C := ∑ i : Fin 3, ∑ t, b i t * A i t
  have nn (i : Fin 3) (t : Option (Word 3)) := mul_nonneg (hb i t) (pos i t)
  refine ⟨C,sum_nonneg fun i _ => sum_nonneg fun t _ => nn i t,?_⟩
  intro H mh
  calc
    _ ≤ ∑ i : Fin 3, ∑ t, ENNReal.ofReal (b i t) * ENNReal.ofReal (A i t * Real.exp (H (-Real.log r))) :=
      sum_le_sum fun i _ => sum_le_sum fun t _ => mul_le_mul_left' (bound i t H mh) _
    _ = _ := by
      rw [ENNReal.ofReal_mul (sum_nonneg fun i _ => sum_nonneg fun t _ => nn i t)]
      simp only [C, ENNReal.ofReal_sum_of_nonneg (fun i _ => sum_nonneg fun t _ => nn i t),
        ENNReal.ofReal_sum_of_nonneg (fun t _ => nn _ t),ENNReal.ofReal_mul (hb _ _),
        ENNReal.ofReal_mul (pos _ _),Finset.sum_mul,mul_assoc]

/-- Localizing a physical inequality with unsigned lower jet bounds incurs
exactly the magnitudes of the finite commutators already estimated in L². -/
theorem tokamak_outer_localized_inequality (L : Coefficients) (x : V) {r : ℝ} (hr : 0 < r)
    (u : Input 3) (y : V) {K₀ : ℝ} (hK : 0 ≤ K₀) (i : Fin 3)
    (pde : |tokamakOuterOperator L none (u i) y| ≤ K₀ * jetMass 3 u y) :
    let χ := tokamakRadialCutoff x r
    let v : Input 3 := fun k z => χ z * u k z
    |tokamakOuterOperator L none (v i) y| ≤ K₀ * jetMass 3 v y +
      |tokamakOuterCommutator L x r none (u i) y| + K₀ * ∑ k : Fin 3, ∑ w : Word 3,
        |tokamakOuterCommutator L x r (some w) (u k) y| := by
  intro χ v
  have hχ : 0 ≤ χ y := ((tokamak_radial_cutoff_values x hr).2 y).1
  let E := tokamakOuterCommutator L x r
  have each (k : Fin 3) (w : Word 3) :
      χ y * |wordDerivative 3 w (u k) y| ≤ |wordDerivative 3 w (v k) y| + |E (some w) (u k) y| := by
    have h := abs_sub (wordDerivative 3 w (v k) y) (E (some w) (u k) y)
    have id : wordDerivative 3 w (v k) y - E (some w) (u k) y = χ y * wordDerivative 3 w (u k) y := by
      change wordDerivative 3 w (v k) y - (wordDerivative 3 w (v k) y - χ y * wordDerivative 3 w (u k) y) = _
      ring
    rwa [id,abs_mul,abs_of_nonneg hχ] at h
  have sum := sum_le_sum (s := univ) fun k _ => sum_le_sum (s := univ) fun w _ => each k w
  have lower : χ y * jetMass 3 u y ≤ jetMass 3 v y + ∑ k : Fin 3, ∑ w : Word 3, |E (some w) (u k) y| := by
    simpa only [jetMass,Finset.mul_sum,Finset.sum_add_distrib] using sum
  have top : tokamakOuterOperator L none (v i) y = E none (u i) y + χ y * tokamakOuterOperator L none (u i) y := by
    change _ = (_ - _) + _
    ring
  have hpde := mul_le_mul_of_nonneg_left pde hχ
  rw [mul_left_comm] at hpde
  have residual := (abs_add_le (E none (u i) y) (χ y * tokamakOuterOperator L none (u i) y))
  rw [← top,abs_mul,abs_of_nonneg hχ] at residual
  have hl := mul_le_mul_of_nonneg_left lower hK
  dsimp [E] at residual hl
  linarith

/-- On an open smooth patch, the scalar principal product on a Cartesian
component is exactly the same operator applied to the component of the
vector Laplacian in the original magnetic inequality. -/
theorem tokamak_outer_principal_component {O : Set V} (op : IsOpen O) {U : Field}
    (su : ContDiffOn ℝ ∞ U O) (L : Coefficients) (i : Fin 3) :
    EqOn (tokamakOuterOperator L none (fun z => U z i))
      (tokamakPrincipalAction L (fun z => tokamakLaplacian U z i)) O := by
  have point (y : V) (hy : y ∈ O) : tokamakLaplacian (fun z => U z i) y = tokamakLaplacian U y i := by
    have smooth (z : V) (hz : z ∈ O) := su.contDiffAt (op.mem_nhds hz)
    refine Eq.trans ?_ (componentTrace_correct op smooth i hy).symm
    let f : Scalar := fun z => U z i
    have s : ContDiffAt ℝ ∞ f y := contDiffAt_pi.mp (smooth y hy) i
    have d := (s.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    change (∑ j : Fin 3, fderiv ℝ (fderiv ℝ f) y (basisVec j) (basisVec j)) =
      ∑ j : Fin 3, cartesianPartial j (cartesianPartial j f) y
    apply sum_congr rfl
    intro j _
    exact (DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ ℝ (basisVec j)).hasFDerivAt.comp y d.hasFDerivAt).fderiv)
      (basisVec j)).symm
  intro y hy
  have near := (show EqOn _ _ O from fun _ h => point _ h).eventuallyEq_of_mem (op.mem_nhds hy)
  unfold tokamakOuterOperator tokamakPrincipalAction
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    congrArg (_ * ·) ((partial_germ (partial_germ near k) j).self_of_nhds)

/-- The original smooth input supplies the same coefficient profile and local
fourth-order bound as the outer-cutoff estimate. Each sufficiently small
positive outer radius works for every choice of rotation and weight. -/
theorem strongQS_axis_outer_residual_L2 {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ α : Scalar, ∀ x ∈ closure Ω, grad ψ x = 0 → ∃ rMax K₀ : ℝ, 0 < rMax ∧ 0 < K₀ ∧
      (∀ y ∈ closedBall x (2*rMax), y ∈ Ω ∧ TokamakFourthOrderBounds B p α y K₀) ∧
      ∀ r : ℝ, 0 < r → r ≤ rMax → ∀ a o : V, ∀ b : Fin 3 → Option (Word 3) → ℝ, (∀ i t, 0 ≤ b i t) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ → ℝ, MonotoneOn H (Icc (-Real.log (2*r)) (-Real.log r)) →
          (∑ i : Fin 3, ∑ t : Option (Word 3), ENNReal.ofReal (b i t) * eLpNorm (fun y =>
            Real.exp (H (-Real.log (cartLength (y-x)))) *
            tokamakOuterCommutator (tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α)) x r t
              (fun z => corrected (K a o) B p z i) y) 2 volume) ≤ ENNReal.ofReal (C * Real.exp (H (-Real.log r))) := by
  obtain ⟨α,axis⟩ := strongQS_axis_fourth_order_inequality ho he hq
  refine ⟨α,?_⟩
  intro x hx hcrit
  obtain ⟨_,W,K₀,op,mark,inside,positive,_,sm,bound⟩ := axis x hx hcrit
  obtain ⟨d,hd,close⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds mark)
  have sub : closedBall x (2*(d/4)) ⊆ W := (closedBall_subset_ball (by linarith)).trans close
  refine ⟨d/4,K₀,by positivity,positive,fun y hy => ⟨inside (sub hy),(bound y (sub hy)).1⟩,?_⟩
  intro r pos small a o b hb
  have regular : ContDiffOn ℝ ∞ (corrected (K a o) B p) W := fun y hy =>
    (tokamak_corrected_regular he (subset_closure (inside hy)) a o).1.contDiffWithinAt
  exact tokamak_outer_residual_L2 op _ (fun j k => sm (.second j k)) _ regular x pos
    ((closedBall_subset_closedBall (by linarith)).trans sub) b hb

#print axioms tokamak_outer_commutator_support
#print axioms tokamak_outer_commutator_memLp
#print axioms tokamak_outer_localized_inequality
#print axioms tokamak_outer_residual_L2
#print axioms tokamak_outer_principal_component
#print axioms strongQS_axis_outer_residual_L2
end QSR.Target
