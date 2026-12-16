import QSR.TokamakModelCriterion

/-! Composition of two genuine second-order weighted estimates on punctured Cartesian tests. -/
noncomputable section
namespace T1ProductAssembly
open QSR.LocalJet QSR.Target QSR.TokamakScalarCommutator QSR.TokamakRellich
open Set Metric MeasureTheory Filter Finset Matrix
open scoped ContDiff Topology ENNReal
open private partial_derivative_commute from QSR.TokamakScalarCommutator
open private partial_bound from QSR.TokamakInnerCommutator
open private physical_norm_bounds from QSR.TokamakCutoffDecay
open private length_shift from QSR.TokamakOuterResidual

private def Directions : ℕ → Type
  | 0 => Unit
  | n+1 => Fin 3 × Directions n

private instance directionsFinite (n : ℕ) : Fintype (Directions n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => letI := ih; exact inferInstanceAs (Fintype (Fin 3 × Directions n))

private theorem directions_card (n : ℕ) : Fintype.card (Directions n) = 3^n := by
  induction n with
  | zero => change Fintype.card Unit = 3^0; simp
  | succ n ih =>
    change Fintype.card (Fin 3 × Directions n) = _
    rw [Fintype.card_prod,ih,Fintype.card_fin,pow_succ,mul_comm]

private def physicalPartial : (k : ℕ) → Directions k → Scalar → Scalar
  | 0, _, f => f
  | k+1, (i,w), f => physicalPartial k w (cartesianPartial i f)

private theorem partial_s {f : Scalar} (sf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (cartesianPartial i f) := (sf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem punctured_test_partial {x : V} {R : ℝ} {f : Scalar} (test : TokamakPuncturedTest x R f) (i : Fin 3) :
    TokamakPuncturedTest x R (cartesianPartial i f) := by
  have supp : tsupport (cartesianPartial i f) ⊆ tsupport f := by
    apply closure_minimal _ isClosed_closure
    intro y nz
    exact support_fderiv_subset ℝ (fun z => nz (by simp [cartesianPartial,z]))
  exact ⟨partial_s test.1 i,HasCompactSupport.of_support_subset_isCompact test.2.1
    ((subset_tsupport _).trans supp),supp.trans test.2.2⟩

theorem punctured_test_laplacian {x : V} {R : ℝ} {f : Scalar} (test : TokamakPuncturedTest x R f) :
    TokamakPuncturedTest x R (tokamakLaplacian f) := by
  have sm : ContDiff ℝ ∞ (tokamakLaplacian f) := ContDiff.sum fun i _ =>
    ((((test.1.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiff_const (c := basisVec i))).clm_apply (contDiff_const (c := basisVec i)))
  have supp : tsupport (tokamakLaplacian f) ⊆ tsupport f := by
    apply closure_minimal _ isClosed_closure
    intro y pick
    by_contra h
    have z := not_mem_tsupport_iff_eventuallyEq.mp h
    have d : fderiv ℝ f =ᶠ[𝓝 y] 0 := by simpa using z.fderiv (𝕜 := ℝ)
    exact pick (by simp [tokamakLaplacian,d.fderiv_eq (𝕜 := ℝ)])
  exact ⟨sm,HasCompactSupport.of_support_subset_isCompact test.2.1 ((subset_tsupport _).trans supp),supp.trans test.2.2⟩

private theorem word_test {x : V} {R : ℝ} {f : Scalar} (test : TokamakPuncturedTest x R f)
    (k : ℕ) (w : Directions k) : TokamakPuncturedTest x R (physicalPartial k w f) := by
  induction k generalizing f with
  | zero => exact test
  | succ k ih => exact ih (punctured_test_partial test w.1) w.2

private theorem lap_expr {f : Scalar} (sf : ContDiff ℝ ∞ f) :
    tokamakLaplacian f = fun y => ∑ i, derivative (.second i i) f y := by
  funext y
  apply sum_congr rfl
  intro i _
  have d := (ContinuousLinearMap.apply ℝ ℝ (basisVec i)).hasFDerivAt.comp y
    ((sf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y).hasFDerivAt
  exact (DFunLike.congr_fun d.fderiv (basisVec i)).symm

theorem physical_partial_laplacian {f : Scalar} (sf : ContDiff ℝ ∞ f) (i : Fin 3) :
    tokamakLaplacian (cartesianPartial i f) = cartesianPartial i (tokamakLaplacian f) := by
  rw [lap_expr sf,lap_expr (partial_s sf i)]
  funext y
  change _ = fderiv ℝ (fun z => ∑ j, derivative (.second j j) f z) y (basisVec i)
  rw [fderiv_sum (A := fun j => derivative (.second j j) f) (u := univ) (fun j _ => ((partial_s (partial_s sf j) j).differentiable (by simp) y))]
  simp only [ContinuousLinearMap.sum_apply]
  exact sum_congr rfl (fun j _ => (partial_derivative_commute isOpen_univ sf.contDiffOn i (.second j j) (mem_univ y)).symm)

private theorem lap_word {f : Scalar} (sf : ContDiff ℝ ∞ f) (k : ℕ) (w : Directions k) :
    tokamakLaplacian (physicalPartial k w f) = physicalPartial k w (tokamakLaplacian f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    change tokamakLaplacian (physicalPartial k w.2 (cartesianPartial w.1 f)) =
      physicalPartial k w.2 (cartesianPartial w.1 (tokamakLaplacian f))
    rw [ih (partial_s sf w.1),physical_partial_laplacian sf]

theorem derivative_norm_le_coordinate_sum {f : Scalar} (sf : ContDiff ℝ ∞ f) (y : V) (n : ℕ) :
    ‖iteratedFDeriv ℝ (n+1) f y‖ ≤ ∑ i, ‖iteratedFDeriv ℝ n (cartesianPartial i f) y‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (sum_nonneg (fun _ _ => norm_nonneg _))
  intro m
  let z := m (Fin.last n)
  let v := Fin.init m
  let L := iteratedFDeriv ℝ n (fderiv ℝ f) y v
  have desc (i : Fin 3) : L (basisVec i) = iteratedFDeriv ℝ n (cartesianPartial i f) y v :=
    (iteratedFDeriv_clm_apply_const_apply (sf.fderiv_right (m := ∞) (by simp))
      (WithTop.coe_le_coe.mpr (show (n:ℕ∞) ≤ ⊤ from le_top))).symm
  have rec : ∑ i, z i • basisVec i = z := by ext j; simp [basisVec,Finset.sum_apply,Pi.single_apply]
  rw [iteratedFDeriv_succ_apply_right]
  change ‖L z‖ ≤ _
  calc
    ‖L z‖ = ‖∑ i, z i • L (basisVec i)‖ := by
      apply congrArg norm
      calc
        _ = L (∑ i, z i • basisVec i) := congrArg L rec.symm
        _ = _ := by simp
    _ ≤ ∑ i, ‖z i • L (basisVec i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖z‖*(‖iteratedFDeriv ℝ n (cartesianPartial i f) y‖ * ∏ j, ‖v j‖) := by
      apply sum_le_sum
      intro i _
      rw [norm_smul,desc]
      exact mul_le_mul (norm_le_pi_norm z i) ((iteratedFDeriv ℝ n (cartesianPartial i f) y).le_opNorm v)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by
      rw [Fin.prod_univ_castSucc]
      simp [Fin.init,v,z,Finset.sum_mul,Finset.mul_sum,mul_comm,mul_assoc,mul_left_comm]

private theorem word_bounds {f : Scalar} (sf : ContDiff ℝ ∞ f) (y : V) (k j : ℕ) :
    (∀ w : Directions k, ‖iteratedFDeriv ℝ j (physicalPartial k w f) y‖ ≤ ‖iteratedFDeriv ℝ (j+k) f y‖) ∧
    ‖iteratedFDeriv ℝ (j+k) f y‖ ≤ ∑ w : Directions k, ‖iteratedFDeriv ℝ j (physicalPartial k w f) y‖ := by
  induction k generalizing f j with
  | zero =>
    constructor
    · intro w; exact le_rfl
    · change _ ≤ ∑ _ : Unit, ‖iteratedFDeriv ℝ j f y‖
      simp
  | succ k ih =>
    constructor
    · intro w
      exact ((ih (partial_s sf w.1) j).1 w.2).trans (partial_bound sf.contDiffAt w.1 (j+k))
    · change _ ≤ ∑ w : Fin 3 × Directions k, ‖iteratedFDeriv ℝ j (physicalPartial k w.2 (cartesianPartial w.1 f)) y‖
      rw [Fintype.sum_prod_type]
      exact (derivative_norm_le_coordinate_sum sf y (j+k)).trans (sum_le_sum (fun i _ => (ih (partial_s sf i) j).2))

/-- The three profiles used on complete Cartesian derivatives of respective order k. -/
def shiftedProfile (L A : ℝ) (k : Fin 3) (t : ℝ) : ℝ :=
  logProfile L A t + ((2-k.val : ℕ):ℝ)*t + Real.log (1+A*Real.exp (-t))/2

theorem shifted_profile_geometry {A : ℝ} (nonneg : 0 ≤ A) (L : ℝ) (k : Fin 3) :
    ContDiff ℝ ∞ (shiftedProfile L A k) ∧
    ∀ t, let h := A * Real.exp (-t)
      deriv (deriv (shiftedProfile L A k)) t = h + h/(2*(1+h)^2) := by
  let h (t : ℝ) := A*Real.exp (-t)
  have nn (t : ℝ) : 0 ≤ h t := mul_nonneg nonneg (Real.exp_pos _).le
  have hs : ContDiff ℝ ∞ h := contDiff_const.mul contDiff_id.neg.exp
  have dn (t : ℝ) : HasDerivAt h (-(h t)) t := by
    simpa [h] using ((hasDerivAt_id t).neg.exp.const_mul A)
  have nz (t : ℝ) : 1+h t ≠ 0 := by linarith [nn t]
  have sm : ContDiff ℝ ∞ (shiftedProfile L A k) := ((log_profile_derivatives L A).1.add (contDiff_const.mul contDiff_id)).add
    (((contDiff_const.add hs).log nz).div_const 2)
  refine ⟨sm,?_⟩
  let c : ℝ := (2-k.val : ℕ)
  let d (t : ℝ) := (L+c)-h t-h t/(2*(1+h t))
  have first : deriv (shiftedProfile L A k) = d := by
    funext t
    have step := (((((hasDerivAt_id t).const_mul L).add (dn t)).add ((hasDerivAt_id t).const_mul c)).add
      (((dn t).const_add 1).log (nz t) |>.div_const 2))
    change deriv (fun u => (L*u+h u)+c*u+Real.log (1+h u)/2) t = _
    simp only [id_eq] at step
    rw [step.deriv]
    dsimp only [d]; field_simp [nz t]; ring
  intro t
  rw [first]
  have den : 2*(1+h t) ≠ 0 := mul_ne_zero (by norm_num) (nz t)
  have st := ((dn t).const_sub (L+c)).sub ((dn t).div (((dn t).const_add 1).const_mul 2) den)
  change deriv d t = h t+h t/(2*(1+h t)^2)
  rw [show deriv d t = _ from st.deriv]
  field_simp [nz t]; ring

def radius (x y : V) := cartLength (y-x)
def clock (x y : V) := -Real.log (radius x y)
def stage (τ : ℝ) (j : Fin 3) : ℝ := ![τ,1,τ⁻¹] j

private theorem stage_pos {τ : ℝ} (pos : 0 < τ) (j : Fin 3) : 0 < stage τ j := by
  fin_cases j <;> simp [stage,pos]

def secondWeight (x : V) (τ : ℝ) (H : ℝ → ℝ) (j : Fin 3) (y : V) : ℝ :=
  stage τ j * (Real.exp (H (clock x y)) * Real.sqrt (1 + deriv (deriv H) (clock x y))) /
    radius x y^(2-j.val)

/-- Physical second-order nondivergence or flat estimate, with its three
Fréchet layers and genuine curvature H'' at the logarithmic radius. -/
def SecondOrderEstimate (D : Scalar → Scalar) (x : V) (R τ C : ℝ) (H : ℝ → ℝ) : Prop :=
  ∀ g : Scalar, TokamakPuncturedTest x R g → ∀ j : Fin 3,
    eLpNorm (fun y => secondWeight x τ H j y * ‖iteratedFDeriv ℝ j.val g y‖) 2 volume ≤
    ENNReal.ofReal C * eLpNorm (fun y => Real.exp (H (clock x y)) * D g y) 2 volume

theorem shifted_exponential_at_radius {A : ℝ} (nonneg : 0 ≤ A) (L : ℝ) (k : Fin 3) {r : ℝ} (pos : 0 < r) :
    Real.exp (shiftedProfile L A k (-Real.log r)) =
      Real.exp (logProfile L A (-Real.log r))*Real.sqrt (1+A*r)/r^(2-k.val) := by
  have nn : 0 < 1+A*r := by positivity
  unfold shiftedProfile
  rw [Real.exp_add,Real.exp_add,Real.exp_nat_mul,Real.exp_neg,Real.exp_log pos,
    Real.exp_half,neg_neg,Real.exp_log pos,Real.exp_log nn,inv_pow]
  ring

private theorem second_nonnegative {τ : ℝ} (pos : 0 < τ) (x : V) (H : ℝ → ℝ) (j : Fin 3) (y : V) :
    0 ≤ secondWeight x τ H j y := by
  unfold secondWeight
  exact div_nonneg (mul_nonneg (stage_pos pos _).le (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)))
    (pow_nonneg (Real.sqrt_nonneg _) _)

private theorem second_measurable {H : ℝ → ℝ} (sm : ContDiff ℝ ∞ H) (x : V) (τ : ℝ) (j : Fin 3) :
    Measurable (secondWeight x τ H j) := by
  have mr : Measurable (radius x) := (length_shift x).measurable
  have mc : Measurable (clock x) := (Real.measurable_log.comp mr).neg
  have dd := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp sm).2).2
  exact (measurable_const.mul ((Real.continuous_exp.measurable.comp (sm.continuous.measurable.comp mc)).mul
    (Real.continuous_sqrt.measurable.comp (measurable_const.add (dd.continuous.measurable.comp mc))))).div
    (mr.pow_const _)

private def totalOrder (j k : Fin 3) : Fin 5 := ⟨j.val+k.val,by have := j.isLt; have := k.isLt; omega⟩

private theorem weight_product {τ L A : ℝ} (tp : 0 < τ) (ap : 0 ≤ A) (x : V) (j k : Fin 3) {y : V}
    (rp : 0 < radius x y) :
    let H := logProfile L A
    let rad := radius x
    let h := tokamakLogWeight (deriv (deriv H)) rad y
    0 ≤ tokamakCarlemanWeight τ h (rad y) (totalOrder j k) ∧
    tokamakCarlemanWeight τ h (rad y) (totalOrder j k) * Real.exp (H (clock x y)) ≤
      stage τ k * secondWeight x τ (shiftedProfile L A k) j y := by
  intro H rad h
  let r := rad y
  let E := Real.exp (H (clock x y))
  have ep : 0 < E := Real.exp_pos _
  have rpos : 0 < r := rp
  have hval : h = A*r := (log_profile_at_radius L A x y rp).2
  let b := Real.sqrt (1+A*r)
  let B := Real.sqrt (1+deriv (deriv (shiftedProfile L A k)) (clock x y))
  have hp : 0 ≤ A*r := mul_nonneg ap rp.le
  have cur : deriv (deriv (shiftedProfile L A k)) (clock x y) = A*r+(A*r)/(2*(1+A*r)^2) := by
    simpa [clock,Real.exp_log rp] using (shifted_profile_geometry ap L k).2 (clock x y)
  have bB : 1+A*r ≤ b*B := by
    calc
      _ = b*b := (Real.mul_self_sqrt (show 0 ≤ 1+A*r by linarith)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by
        rw [cur]; exact add_le_add_left (le_add_of_nonneg_right (div_nonneg hp (by positivity))) 1)) (Real.sqrt_nonneg _)
  have ee := shifted_exponential_at_radius ap L k rp
  change Real.exp (shiftedProfile L A k (clock x y)) = E*b/r^(2-k.val) at ee
  have simple : stage τ k * secondWeight x τ (shiftedProfile L A k) j y =
      (stage τ k*stage τ j*E/(r^(2-k.val)*r^(2-j.val)))*(b*B) := by
    unfold secondWeight
    rw [ee]; dsimp only [B,r,rad]; ring
  have target : tokamakCarlemanWeight τ h r (totalOrder j k) =
      stage τ k * stage τ j*(1+A*r)/(r^(2-k.val)*r^(2-j.val)) := by
    rw [hval]
    fin_cases j <;> fin_cases k <;> norm_num [totalOrder,stage,tokamakCarlemanWeight] <;>
      field_simp [rpos.ne',tp.ne'] <;> ring_nf <;> simp
  change 0 ≤ tokamakCarlemanWeight τ h r _ ∧ _
  rw [target,simple]
  constructor
  · exact div_nonneg (mul_nonneg (mul_nonneg (stage_pos tp k).le (stage_pos tp j).le) (by linarith))
      (mul_nonneg (pow_nonneg rp.le _) (pow_nonneg rp.le _))
  · calc
      _ = (stage τ k*stage τ j*E/(r^(2-k.val)*r^(2-j.val)))*(1+A*r) := by dsimp only [E]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left bB (div_nonneg (mul_nonneg (mul_nonneg (stage_pos tp k).le
        (stage_pos tp j).le) ep.le) (mul_nonneg (pow_nonneg rp.le _) (pow_nonneg rp.le _)))

private theorem scale_eLp {a : ℝ} (nn : 0 ≤ a) (F : Scalar) :
    eLpNorm (fun y => a*F y) 2 volume = ENNReal.ofReal a * eLpNorm F 2 volume := by
  simpa only [Pi.smul_def,smul_eq_mul,Real.enorm_eq_ofReal nn] using
    eLpNorm_const_smul a F (2:ℝ≥0∞) volume

private theorem radius_ae (x : V) : ∀ᵐ y ∂(volume : Measure V), 0 < radius x y := by
  have ne : ∀ᵐ y ∂(volume : Measure V), y ∉ ({x} : Set V) := (ae_iff.mpr (by simp))
  filter_upwards [ne] with y hy
  exact (norm_pos_iff.mpr (sub_ne_zero.mpr hy)).trans_le (physical_norm_bounds _).1

/-- A single inner Cartesian word is estimated before any outward summation.
No derivative is ever commuted past the variable outer matrix. -/
private theorem word_estimate {P : Coefficients} {x : V} {R τ L A CA CI : ℝ} (tp : 0 < τ) (ap : 0 ≤ A)
    (outer : SecondOrderEstimate (tokamakPrincipalAction P) x R τ CA (logProfile L A))
    (inner : ∀ k, SecondOrderEstimate tokamakLaplacian x R τ CI (shiftedProfile L A k))
    {f : Scalar} (test : TokamakPuncturedTest x R f) (j k : Fin 3) (w : Directions k.val) :
    let H := logProfile L A
    let g := physicalPartial k.val w f
    let E := fun y => Real.exp (H (clock x y)) * tokamakPrincipalAction P (tokamakLaplacian f) y
    eLpNorm (fun y => stage τ k * (secondWeight x τ (shiftedProfile L A k) j y * ‖iteratedFDeriv ℝ j.val g y‖)) 2 volume ≤
      (ENNReal.ofReal CI*ENNReal.ofReal CA)*eLpNorm E 2 volume := by
  intro H g E
  let O := fun y => secondWeight x τ H k y * ‖iteratedFDeriv ℝ k.val (tokamakLaplacian f) y‖
  let I := fun y => Real.exp (shiftedProfile L A k (clock x y)) * tokamakLaplacian g y
  have ltd := punctured_test_laplacian test
  have domin : eLpNorm (fun y => stage τ k*I y) 2 volume ≤ eLpNorm O 2 volume := by
    apply eLpNorm_mono_ae_real
    filter_upwards [radius_ae x] with y ry
    have dw := (word_bounds ltd.1 y k.val 0).1 w
    simp only [norm_iteratedFDeriv_zero,Nat.zero_add] at dw
    have factor : stage τ k * Real.exp (shiftedProfile L A k (clock x y)) = secondWeight x τ H k y := by
      have hg : deriv (deriv H) (clock x y) = A*radius x y := (log_profile_at_radius L A x y ry).2
      unfold secondWeight
      rw [hg,show Real.exp (shiftedProfile L A k (clock x y)) = _ from shifted_exponential_at_radius ap L k ry]
      unfold H clock; ring
    dsimp only [I,g,O]
    rw [lap_word test.1,← mul_assoc,factor,norm_mul,Real.norm_of_nonneg (second_nonnegative tp x H k y)]
    exact mul_le_mul_of_nonneg_left (dw.trans_eq (congrArg (fun n : ℕ => ‖iteratedFDeriv ℝ n (tokamakLaplacian f) y‖) (Nat.zero_add k.val))) (second_nonnegative tp x H k y)
  have ih := inner k g (word_test test k.val w) j
  have oh := outer (tokamakLaplacian f) ltd k
  change eLpNorm O 2 volume ≤ ENNReal.ofReal CA * eLpNorm E 2 volume at oh
  rw [scale_eLp (stage_pos tp k).le]
  calc
    _ ≤ ENNReal.ofReal (stage τ k)*(ENNReal.ofReal CI*eLpNorm I 2 volume) := mul_le_mul_left' ih _
    _ = ENNReal.ofReal CI*eLpNorm (fun y => stage τ k*I y) 2 volume := by rw [scale_eLp (stage_pos tp k).le]; ring
    _ ≤ ENNReal.ofReal CI*(ENNReal.ofReal CA*eLpNorm E 2 volume) := mul_le_mul_left' (domin.trans oh) _
    _ = _ := (mul_assoc ..).symm

private theorem product_layer {P : Coefficients} {x : V} {R τ L A CA CI : ℝ} (tp : 0 < τ) (ap : 0 ≤ A)
    (outer : SecondOrderEstimate (tokamakPrincipalAction P) x R τ CA (logProfile L A))
    (inner : ∀ k, SecondOrderEstimate tokamakLaplacian x R τ CI (shiftedProfile L A k))
    {f : Scalar} (test : TokamakPuncturedTest x R f) (j k : Fin 3) :
    let H := logProfile L A
    let phase := tokamakLogWeight H (radius x)
    let cur := tokamakLogWeight (deriv (deriv H)) (radius x)
    let E := tokamakCarlemanPrincipal (tokamakOuterOperator P none) phase f
    eLpNorm (tokamakCarlemanLayer τ phase cur (radius x) f (totalOrder j k)) 2 volume ≤
      (3:ℝ≥0∞)^k.val*((ENNReal.ofReal CI*ENNReal.ofReal CA)*eLpNorm E 2 volume) := by
  intro H phase cur E
  let W := fun (w : Directions k.val) (y : V) => stage τ k*(secondWeight x τ (shiftedProfile L A k) j y*
    ‖iteratedFDeriv ℝ j.val (physicalPartial k.val w f) y‖)
  have sm (w : Directions k.val) : AEStronglyMeasurable (W w) volume := by
    have der := ((word_test test k.val w).1.continuous_iteratedFDeriv
      (WithTop.coe_le_coe.mpr (show (j.val:ℕ∞) ≤ ⊤ from le_top))).norm
    exact (measurable_const.mul ((second_measurable (shifted_profile_geometry ap L k).1 x τ j).mul der.measurable)).aestronglyMeasurable
  have dom : eLpNorm (tokamakCarlemanLayer τ phase cur (radius x) f (totalOrder j k)) 2 volume ≤
      eLpNorm (∑ w, W w) 2 volume := by
    apply eLpNorm_mono_ae_real
    filter_upwards [radius_ae x] with y ry
    have factor := weight_product (L := L) tp ap x j k ry
    let base := tokamakCarlemanWeight τ (cur y) (radius x y) (totalOrder j k)*Real.exp (H (clock x y))
    have bn : 0 ≤ base := mul_nonneg factor.1 (Real.exp_pos _).le
    have mult := (word_bounds test.1 y k.val j.val).2
    change ‖tokamakCarlemanWeight τ (cur y) (radius x y) (totalOrder j k) *
      (Real.exp (H (clock x y))*‖iteratedFDeriv ℝ (j.val+k.val) f y‖)‖ ≤ _
    rw [← mul_assoc,Real.norm_of_nonneg (mul_nonneg bn (norm_nonneg _)),Finset.sum_apply]
    calc
      _ ≤ (stage τ k*secondWeight x τ (shiftedProfile L A k) j y) *
        (∑ w : Directions k.val, ‖iteratedFDeriv ℝ j.val (physicalPartial k.val w f) y‖) :=
        mul_le_mul factor.2 mult (norm_nonneg _) (mul_nonneg (stage_pos tp k).le (second_nonnegative tp _ _ _ _))
      _ = _ := by simp only [mul_sum,W,mul_assoc]
  apply dom.trans
  apply (eLpNorm_sum_le (fun i _ => sm i) (by norm_num)).trans
  calc
    _ ≤ ∑ _ : Directions k.val, (ENNReal.ofReal CI*ENNReal.ofReal CA)*eLpNorm E 2 volume :=
      sum_le_sum (fun w _ => word_estimate tp ap outer inner test j k w)
    _ = _ := by simp [directions_card,nsmul_eq_mul]

/-- Five real Fréchet layers for the actual nondivergence product, conditional
only on the two second-order estimates (the three shifted phases for Δ).
The constant 15 is 1+1+1+3+9 and is independent of the phase and the support. -/
theorem product_carleman {P : Coefficients} {x : V} {R τ L A CA CI : ℝ}
    (tp : 0 < τ) (ap : 0 ≤ A) (ca : 0 ≤ CA) (ci : 0 ≤ CI)
    (outer : SecondOrderEstimate (tokamakPrincipalAction P) x R τ CA (logProfile L A))
    (inner : ∀ k, SecondOrderEstimate tokamakLaplacian x R τ CI (shiftedProfile L A k)) :
    TokamakScalarCarleman P x R τ (15*CA*CI) (logProfile L A) := by
  intro f test
  let H := logProfile L A
  let phase := tokamakLogWeight H (radius x)
  let cur := tokamakLogWeight (deriv (deriv H)) (radius x)
  let layer (d : Fin 5) := eLpNorm (tokamakCarlemanLayer τ phase cur (radius x) f d) 2 volume
  let M := eLpNorm (tokamakCarlemanPrincipal (tokamakOuterOperator P none) phase f) 2 volume
  let C := (ENNReal.ofReal CI*ENNReal.ofReal CA)*M
  have each (j k : Fin 3) : layer (totalOrder j k) ≤ (3:ℝ≥0∞)^k.val*C :=
    product_layer tp ap outer inner test j k
  have a : layer 0 ≤ C := by simpa [totalOrder] using each 0 0
  have b : layer 1 ≤ C := by simpa [totalOrder] using each 1 0
  have c : layer 2 ≤ C := by simpa [totalOrder] using each 2 0
  have d : layer 3 ≤ 3*C := by simpa [totalOrder] using each 2 1
  have e : layer 4 ≤ 9*C := by simpa [totalOrder,show (3:ℝ≥0∞)^2=9 by norm_num] using each 2 2
  change (∑ i, layer i) ≤ ENNReal.ofReal (15*CA*CI)*M
  rw [Fin.sum_univ_five]
  calc
    _ ≤ C+C+C+3*C+9*C := add_le_add (add_le_add (add_le_add (add_le_add a b) c) d) e
    _ = _ := by rw [show 15*CA*CI = (CI*CA)*15 by ring,ENNReal.ofReal_mul (mul_nonneg ci ca),ENNReal.ofReal_mul ci]
                norm_num [C]; ring

#print axioms punctured_test_partial
#print axioms derivative_norm_le_coordinate_sum
#print axioms shifted_exponential_at_radius
#print axioms punctured_test_laplacian
#print axioms physical_partial_laplacian
#print axioms shifted_profile_geometry
#print axioms product_carleman
end T1ProductAssembly
