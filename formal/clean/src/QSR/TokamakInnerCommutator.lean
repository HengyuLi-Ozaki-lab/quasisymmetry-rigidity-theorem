import QSR.TokamakOuterResidual
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Complete inner annular commutators at a smooth flat physical point. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.TokamakScalarCommutator
open QSR.TokamakOperatorBound Set Metric Filter MeasureTheory Finset
open scoped Topology ContDiff ENNReal
open private physical_norm_bounds from QSR.TokamakCutoffDecay
open private wordSmooth from QSR.TokamakOperatorBound
open private operator_germ operator_zero length_shift from QSR.TokamakOuterResidual

private theorem basis_norm (i : Fin 3) : ‖basisVec i‖ = 1 := by simp [basisVec,Pi.norm_single]
private theorem order_le (n : ℕ) : (n : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top

private theorem partial_bound {f : Scalar} {y : V} (s : ContDiffAt ℝ ∞ f y) (j : Fin 3) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (cartesianPartial j f) y‖ ≤ ‖iteratedFDeriv ℝ (n+1) f y‖ := by
  simpa only [basis_norm,one_mul,norm_iteratedFDeriv_fderiv,cartesianPartial] using
    (norm_iteratedFDeriv_clm_apply_const (c := basisVec j) (s.fderiv_right (m := ∞) (by simp)) (order_le n))

private theorem word_order {O : Set V} (op : IsOpen O) {f : Scalar} (s : ContDiffOn ℝ ∞ f O)
    {y : V} (hy : y ∈ O) (n : ℕ) (w : Word n) :
    ∃ j ≤ n, ∀ h : ℕ, ‖iteratedFDeriv ℝ h (wordDerivative n w f) y‖ ≤ ‖iteratedFDeriv ℝ (h+j) f y‖ := by
  induction n with
  | zero => exact ⟨0,le_rfl,fun _ => le_rfl⟩
  | succ n ih =>
    rcases w with ⟨⟩ | ⟨i,w⟩
    · exact ⟨0,Nat.zero_le _,fun _ => le_rfl⟩
    · obtain ⟨j,jl,est⟩ := ih w
      refine ⟨j+1,by omega,?_⟩
      intro h
      exact (partial_bound ((wordSmooth op s n w).contDiffAt (op.mem_nhds hy)) i h).trans
        (le_trans (est (h+1)) (le_of_eq (congrArg (fun q : ℕ => ‖iteratedFDeriv ℝ q f y‖) (by omega))))

private theorem lap_bound {f : Scalar} {y : V} (s : ContDiffAt ℝ ∞ f y) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (tokamakLaplacian f) y‖ ≤ 3*‖iteratedFDeriv ℝ (n+2) f y‖ := by
  let F := fderiv ℝ (fderiv ℝ f)
  let g := fun (i : Fin 3) z => F z (basisVec i) (basisVec i)
  have hs : ContDiffAt ℝ ∞ F y := (s.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  have gs (i : Fin 3) : ContDiffAt ℝ ∞ (g i) y := (hs.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have each (i : Fin 3) : ‖iteratedFDeriv ℝ n (g i) y‖ ≤ ‖iteratedFDeriv ℝ (n+2) f y‖ := by
    have a := norm_iteratedFDeriv_clm_apply_const (c := basisVec i) (hs.clm_apply (contDiffAt_const (c := basisVec i))) (order_le n)
    have b := norm_iteratedFDeriv_clm_apply_const (c := basisVec i) hs (order_le n)
    simp only [basis_norm,one_mul] at a b
    exact a.trans (by simpa only [F,norm_iteratedFDeriv_fderiv] using b)
  have sum_eq := iteratedFDerivWithin_sum_apply (f := g) (u := univ) uniqueDiffOn_univ (mem_univ y)
    (fun i _ => ((gs i).of_le (order_le n)).contDiffWithinAt)
  simp only [iteratedFDerivWithin_univ] at sum_eq
  change ‖iteratedFDeriv ℝ n (fun z => ∑ i, g i z) y‖ ≤ _
  rw [sum_eq]
  exact (norm_sum_le ..).trans (by simpa using sum_le_sum (s := univ) (fun i _ => each i))

private def size (L : Coefficients) (y : V) := 1 + 3 * ∑ i : Fin 3, ∑ j : Fin 3, |L (.second i j) y|

private theorem size_pos (L : Coefficients) (y : V) : 0 < size L y := by unfold size; positivity
private theorem size_cont (L : Coefficients) {x : V} (c : ∀ i j, ContinuousAt (L (.second i j)) x) :
    ContinuousAt (size L) x :=
  by
    unfold size
    simp only [Fin.sum_univ_three]
    have one (i : Fin 3) := (((c i 0).abs.add (c i 1).abs).add (c i 2).abs)
    exact continuousAt_const.add (continuousAt_const.mul (((one 0).add (one 1)).add (one 2)))

private theorem operator_bound {O : Set V} (op : IsOpen O) (L : Coefficients) {f : Scalar}
    (sf : ContDiffOn ℝ ∞ f O) {y : V} (hy : y ∈ O) {Z : ℝ} (hz : 0 ≤ Z)
    (jet : ∀ n ≤ 4, ‖iteratedFDeriv ℝ n f y‖ ≤ Z) (t : Option (Word 3)) :
    |tokamakOuterOperator L t f y| ≤ size L y * Z := by
  have summ : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, |L (.second i j) y| := by positivity
  cases t with
  | some w =>
    obtain ⟨j,hj,b⟩ := word_order op sf hy 3 w
    have der := b 0
    simp only [norm_iteratedFDeriv_zero,Nat.zero_add,Real.norm_eq_abs] at der
    rw [show (0:ℕ)+j=j by omega] at der
    exact (der.trans (jet j (by omega))).trans (le_mul_of_one_le_left hz
      (by unfold size; linarith))
  | none =>
    have sy := sf.contDiffAt (op.mem_nhds hy)
    have lap : ContDiffAt ℝ ∞ (tokamakLaplacian f) y := ContDiffAt.sum fun _ _ =>
      (((sy.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).clm_apply
        contDiffAt_const).clm_apply contDiffAt_const
    have dd (i j : Fin 3) : |derivative (.second i j) (tokamakLaplacian f) y| ≤ 3*Z := by
      have a := partial_bound ((lap.fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiffAt_const (c := basisVec j))) i 0
      rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at a
      exact ((a.trans (partial_bound lap j 1)).trans (lap_bound sy 2)).trans
        (mul_le_mul_of_nonneg_left (jet 4 le_rfl) (by norm_num))
    unfold tokamakOuterOperator tokamakPrincipalAction
    calc
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |L (.second i j) y| * (3*Z) := by
        apply (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum _)
        intro i _
        apply (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum _)
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (dd i j) (abs_nonneg _)
      _ ≤ _ := by unfold size; simp only [← Finset.sum_mul]; nlinarith

/-- The two annular cutoff orientations. The second choice leaves the field
unchanged away from its inner puncture. -/
def tokamakAnnularCut (punctured : Bool) (x : V) (ρ : ℝ) : Scalar :=
  if punctured then fun y => 1 - tokamakRadialCutoff x ρ y else tokamakRadialCutoff x ρ

def tokamakInnerCommutator (punctured : Bool) (L : Coefficients) (x : V) (ρ : ℝ)
    (t : Option (Word 3)) (f : Scalar) (y : V) : ℝ :=
  let c := tokamakAnnularCut punctured x ρ
  tokamakOuterOperator L t (fun z => c z * f z) y - c y * tokamakOuterOperator L t f y

private theorem cut_regular (b : Bool) (x : V) {ρ : ℝ} (hp : 0 < ρ) :
    ContDiff ℝ ∞ (tokamakAnnularCut b x ρ) ∧ ∀ y, 0 ≤ tokamakAnnularCut b x ρ y ∧ tokamakAnnularCut b x ρ y ≤ 1 := by
  obtain ⟨smooth,vals⟩ := tokamak_radial_cutoff_values x hp
  cases b with
  | false => exact ⟨smooth,fun y => ⟨(vals y).1,(vals y).2.1⟩⟩
  | true => exact ⟨contDiff_const.sub smooth,fun y => ⟨sub_nonneg.mpr (vals y).2.1,sub_le_self _ (vals y).1⟩⟩

private theorem cut_bounds (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ b x (ρ : ℝ), 0 < ρ → ∀ y,
    ‖iteratedFDeriv ℝ j (tokamakAnnularCut b x ρ) y‖ ≤ C/ρ^j := by
  obtain ⟨C,hC,est⟩ := tokamak_radial_cutoff_derivatives j
  refine ⟨max C 1,by have := le_max_right C 1; linarith,?_⟩
  intro b x ρ hp y
  have rise := div_le_div_of_nonneg_right (le_max_left C 1) (pow_nonneg hp.le j)
  cases b with
  | false => exact (est x ρ hp y).trans rise
  | true =>
    by_cases h : j=0
    · subst j
      have bds := (cut_regular true x hp).2 y
      simpa only [norm_iteratedFDeriv_zero,pow_zero,div_one,Real.norm_eq_abs,abs_of_nonneg bds.1]
        using (show ‖iteratedFDeriv ℝ 0 (tokamakAnnularCut true x ρ) y‖ ≤ (max C 1)/ρ^0 from by
          rw [norm_iteratedFDeriv_zero,pow_zero,div_one, Real.norm_eq_abs,abs_of_nonneg bds.1]
          exact bds.2.trans (le_max_right _ _))
    · let c := tokamakRadialCutoff x ρ
      have s := (tokamak_radial_cutoff_values x hp).1
      have split := iteratedFDerivWithin_add_apply' (𝕜 := ℝ) (s := (univ : Set V)) (i := j)
        (f := fun _ : V => (1:ℝ)) (g := -c) contDiffWithinAt_const
        ((s.neg.of_le (order_le j)).contDiffWithinAt) uniqueDiffOn_univ (mem_univ y)
      simp only [iteratedFDerivWithin_univ,iteratedFDeriv_const_of_ne h,Pi.zero_apply,
        iteratedFDeriv_neg_apply,zero_add] at split
      change ‖iteratedFDeriv ℝ j (fun z => 1 + (-c) z) y‖ ≤ _
      rw [split,norm_neg]
      exact (est x ρ hp y).trans rise

private theorem constant_germ {x : V} {c : Scalar} {f : Scalar} (L : Coefficients) (t : Option (Word 3))
    {b : ℝ} (bin : b = 0 ∨ b = 1) (h : c =ᶠ[𝓝 x] fun _ => b) :
    tokamakOuterOperator L t (fun z => c z*f z) x = c x * tokamakOuterOperator L t f x := by
  rcases bin with rfl | rfl
  · have z : (fun z => c z * f z) =ᶠ[𝓝 x] (0 : Scalar) := by filter_upwards [h] with z hz; simp [hz]
    rw [operator_germ z L t,operator_zero,h.self_of_nhds]; simp
  · have z : (fun z => c z * f z) =ᶠ[𝓝 x] f := by filter_upwards [h] with z hz; simp [hz]
    rw [operator_germ z L t,h.self_of_nhds,one_mul]

private theorem annulus (b : Bool) (L : Coefficients) (x : V) {ρ : ℝ} (hp : 0 < ρ)
    (t : Option (Word 3)) (f : Scalar) {y : V} (a : tokamakInnerCommutator b L x ρ t f y ≠ 0) :
    ρ ≤ cartLength (y-x) ∧ cartLength (y-x) ≤ 2*ρ := by
  cases b with
  | false => exact tokamak_outer_commutator_support L x hp t f a
  | true =>
    let c := tokamakAnnularCut true x ρ
    have vals := (tokamak_radial_cutoff_values x hp).2
    have impossible {β : ℝ} (hβ : β=0 ∨ β=1) (h : c =ᶠ[𝓝 y] fun _ => β) : False :=
      a (sub_eq_zero.mpr (constant_germ L t hβ h))
    constructor
    · by_contra! small
      apply impossible (Or.inl rfl)
      filter_upwards [(length_shift x).continuousAt.eventually_lt (continuousAt_const (y := ρ)) small] with z hz
      simp [c,tokamakAnnularCut,(vals z).2.2.1 hz.le]
    · by_contra! large
      apply impossible (Or.inr rfl)
      filter_upwards [(continuousAt_const (y := 2*ρ)).eventually_lt (length_shift x).continuousAt large] with z hz
      simp [c,tokamakAnnularCut,(vals z).2.2.2 hz.le]

private theorem product_bounds {O : Set V} (op : IsOpen O) {f : Scalar} (sf : ContDiffOn ℝ ∞ f O)
    (b : Bool) (x : V) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ y ∈ O, ∀ Z : ℝ, 0 ≤ Z →
      (∀ j ≤ 4, ‖iteratedFDeriv ℝ j f y‖ ≤ Z) →
      ∀ n ≤ 4, ‖iteratedFDeriv ℝ n (fun z => tokamakAnnularCut b x ρ z * f z) y‖ ≤ D/ρ^4 * Z := by
  choose C hC cuts using cut_bounds
  let D := ∑ n ∈ range 5, ∑ j ∈ range (n+1), (n.choose j : ℝ)*C j
  have nonneg (n j : ℕ) : 0 ≤ (n.choose j : ℝ)*C j := mul_nonneg (by positivity) (hC j)
  refine ⟨D,sum_nonneg fun n _ => sum_nonneg fun j _ => nonneg n j,?_⟩
  intro ρ hp hs y hy Z hZ jets n hn
  have h := norm_iteratedFDerivWithin_mul_le ((cut_regular b x hp).1.contDiffOn) sf op.uniqueDiffOn hy (order_le n)
  simp only [iteratedFDerivWithin_of_isOpen _ op hy] at h
  apply h.trans
  have term (j : ℕ) (hj : j ∈ range (n+1)) : (n.choose j : ℝ) *
      ‖iteratedFDeriv ℝ j (tokamakAnnularCut b x ρ) y‖ * ‖iteratedFDeriv ℝ (n-j) f y‖ ≤
      ((n.choose j : ℝ)*C j) * (ρ^4)⁻¹ * Z := by
    have order : j ≤ 4 := by have := mem_range.mp hj; omega
    have pw := pow_le_pow_of_le_one hp.le hs order
    have cut := (cuts j b x ρ hp y).trans (div_le_div_of_nonneg_left (hC j) (pow_pos hp 4) pw)
    rw [div_eq_mul_inv] at cut
    have v := mul_le_mul_of_nonneg_left cut (show 0 ≤ (n.choose j : ℝ) by positivity)
    rw [← mul_assoc] at v
    exact mul_le_mul v (jets (n-j) (by omega)) (norm_nonneg _) (mul_nonneg (nonneg n j) (by positivity))
  apply (sum_le_sum term).trans
  simp only [← Finset.sum_mul,div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hZ
  exact single_le_sum (f := fun i => ∑ j ∈ range (i+1), (i.choose j : ℝ)*C j)
    (fun i _ => sum_nonneg fun j _ => nonneg i j) (mem_range.mpr (by omega : n < 5))

/-- A fixed logarithmic weight is allowed an arbitrary finite polynomial loss
on shrinking physical annuli. No Carleman estimate is required in this limit. -/
def TokamakInnerWeightBound (x : V) (H : ℝ → ℝ) : Prop :=
  ∃ m : ℕ, ∃ W : ℝ, 0 ≤ W ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ y : V,
    ρ ≤ cartLength (y-x) → cartLength (y-x) ≤ 2*ρ →
      Real.exp (H (-Real.log (cartLength (y-x)))) ≤ W/ρ^m

/-- A one-dimensional upper log-affine envelope for the fixed weight implies
the physical annular condition. The constants may depend on the fixed weight. -/
theorem tokamak_log_affine_inner_weight (x : V) (H : ℝ → ℝ) (m : ℕ) (A s₀ : ℝ)
    (growth : ∀ s ≥ s₀, H s ≤ A + (m:ℝ)*s) : TokamakInnerWeightBound x H := by
  refine ⟨m,Real.exp A,(Real.exp_pos _).le,?_⟩
  have small : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ < Real.exp (-s₀)/2 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [self_mem_nhdsWithin,small] with ρ hρ near
  have hp : 0 < ρ := hρ
  intro y lo hi
  let r := cartLength (y-x)
  have rp : 0 < r := hp.trans_le lo
  have tiny : r < Real.exp (-s₀) := lt_of_le_of_lt hi (by linarith)
  have lg : s₀ ≤ -Real.log r := by linarith [(Real.log_lt_iff_lt_exp rp).mpr tiny]
  calc
    _ ≤ Real.exp (A+(m:ℝ)*(-Real.log r)) := Real.exp_le_exp.mpr (growth _ lg)
    _ = Real.exp A / r^m := by
      rw [Real.exp_add,mul_neg,Real.exp_neg,Real.exp_nat_mul,Real.exp_log rp]
      rfl
    _ ≤ _ := div_le_div_of_nonneg_left (Real.exp_pos _).le (pow_pos hp _) (pow_le_pow_left₀ hp.le lo _)

/-- Each full signed fourth- or lower-order commutator tends to zero in
physical L² when the scalar field has zero jets at the centre. -/
theorem tokamak_flat_inner_commutator_L2 {O : Set V} (op : IsOpen O) {x : V} (hx : x ∈ O)
    (L : Coefficients) (sl : ∀ j k, ContinuousAt (L (.second j k)) x) {f : Scalar} (sf : ContDiffOn ℝ ∞ f O)
    (flat : ∀ j, iteratedFDeriv ℝ j f x = 0) (b : Bool) (t : Option (Word 3)) (H : ℝ → ℝ)
    (wh : TokamakInnerWeightBound x H) :
    Tendsto (fun ρ => eLpNorm (fun y => Real.exp (H (-Real.log (cartLength (y-x)))) *
      tokamakInnerCommutator b L x ρ t f y) 2 volume) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨m,W,hW,wb⟩ := wh
  let N := m+5
  let A := size L x + 1
  have a0 : 0 < A := by dsimp [A]; linarith [size_pos L x]
  obtain ⟨D,hD,prod⟩ := product_bounds op sf b x
  have sm (j : Fin 5) : ∀ᶠ y in 𝓝 x, ‖iteratedFDeriv ℝ j.val f y‖ ≤ ‖y-x‖^N := by
    simpa only [one_mul,norm_pow,norm_norm] using
      (tokamak_flat_iterated_decay (sf.contDiffAt (op.mem_nhds hx)) flat N j.val).bound zero_lt_one
  have hO : ∀ᶠ z in 𝓝 x, z ∈ O := op.mem_nhds hx
  have loc := hO.and ((size_cont L sl).eventually_lt (continuousAt_const (y := A))
    (by dsimp [A]; linarith))
  obtain ⟨d,hd,near⟩ := Metric.mem_nhds_iff.mp (loc.and (Filter.eventually_all.mpr sm))
  let E := fun (ρ : ℝ) y => Real.exp (H (-Real.log (cartLength (y-x)))) * tokamakInnerCommutator b L x ρ t f y
  let B := W*A*(D+1)*2^N
  have B0 : 0 ≤ B := by dsimp [B]; positivity
  let μ : Measure V := volume.restrict (ball x 1)
  let M := (μ univ)^(2:ℝ≥0∞).toReal⁻¹
  have finite : M ≠ ∞ := by
    apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
    simp [μ]
  have small (s : ℝ) (pos : 0<s) : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ < s :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds pos)
  have total : ∀ᶠ ρ : ℝ in 𝓝[>] 0, eLpNorm (E ρ) 2 volume ≤ M * ENNReal.ofReal (B*ρ) := by
    filter_upwards [self_mem_nhdsWithin,small (1/2) (by norm_num),small (d/2) (half_pos hd),wb] with ρ hρ one close weight
    have hp : 0 < ρ := hρ
    have supp : Function.support (E ρ) ⊆ ball x 1 := by
      intro y hy
      have nz : tokamakInnerCommutator b L x ρ t f y ≠ 0 := fun e => hy (by simp [E,e])
      rw [mem_ball,dist_eq_norm]
      exact ((physical_norm_bounds _).1.trans (annulus b L x hp t f nz).2).trans_lt (by linarith)
    rw [← eLpNorm_restrict_eq_of_support_subset supp]
    apply eLpNorm_le_of_ae_bound (μ := μ)
    apply Eventually.of_forall
    intro y
    by_cases zero : tokamakInnerCommutator b L x ρ t f y = 0
    · simp only [E,zero,mul_zero,norm_zero]; positivity
    obtain ⟨lo,hi⟩ := annulus b L x hp t f zero
    have nearY : ‖y-x‖ ≤ 2*ρ := (physical_norm_bounds _).1.trans hi
    have inBall : y ∈ ball x d := by rw [mem_ball,dist_eq_norm]; exact nearY.trans_lt (by linarith)
    obtain ⟨⟨hy,sz⟩,jet⟩ := near inBall
    let Z := (2*ρ)^N
    have z0 : 0 ≤ Z := by dsimp [Z]; positivity
    have jets (j : ℕ) (hj : j ≤ 4) : ‖iteratedFDeriv ℝ j f y‖ ≤ Z :=
      (jet ⟨j,by omega⟩).trans (pow_le_pow_left₀ (norm_nonneg _) nearY _)
    let c := tokamakAnnularCut b x ρ
    have cut := cut_regular b x hp
    have gain : 1 ≤ (ρ^4)⁻¹ := (one_le_inv₀ (pow_pos hp _)).mpr (pow_le_one₀ hp.le (by linarith))
    have lam := operator_bound op L sf hy z0 jets t
    have top := operator_bound op L (cut.1.contDiffOn.mul sf) hy
      (mul_nonneg (div_nonneg hD (pow_nonneg hp.le _)) z0) (prod ρ hp (by linarith) y hy Z z0 jets) t
    have cm : |tokamakInnerCommutator b L x ρ t f y| ≤ A*(D+1)*(ρ^4)⁻¹*Z := by
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_of_nonneg (cut.2 y).1]
      have second := mul_le_mul (cut.2 y).2 lam (abs_nonneg _) zero_le_one
      have sg := mul_le_mul_of_nonneg_right sz.le z0
      have big := mul_le_mul_of_nonneg_left gain (mul_nonneg a0.le z0)
      have first := top.trans (mul_le_mul_of_nonneg_right sz.le
        (mul_nonneg (div_nonneg hD (pow_nonneg hp.le _)) z0))
      rw [div_eq_mul_inv] at first
      rw [one_mul] at second
      rw [mul_one] at big
      exact (add_le_add first (second.trans (sg.trans big))).trans_eq (by ring)
    have wt := mul_le_mul (weight y lo hi) cm (abs_nonneg _) (div_nonneg hW (pow_nonneg hp.le _))
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    apply wt.trans_eq
    dsimp [Z,B,N]
    rw [mul_pow,pow_add,div_eq_mul_inv]
    field_simp [hp.ne']
    ring
  have norm_lim : Tendsto (fun ρ : ℝ => B*ρ) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_const.mul continuous_id : Continuous (fun y : ℝ => B*y)).continuousAt
      (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have cap : Tendsto (fun ρ : ℝ => M*ENNReal.ofReal (B*ρ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero,mul_zero] using
      ENNReal.Tendsto.const_mul (a := M) (ENNReal.tendsto_ofReal norm_lim) (Or.inr finite)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds cap
    (Eventually.of_forall fun _ => zero_le _) total

/-- The complete commutator of a field with both radial cutoffs in place. -/
def tokamakDoubleCommutator (L : Coefficients) (x : V) (r ρ : ℝ) (t : Option (Word 3)) (f : Scalar)
    (y : V) : ℝ :=
  let c := fun z => tokamakRadialCutoff x r z * tokamakAnnularCut true x ρ z
  tokamakOuterOperator L t (fun z => c z * f z) y - c y * tokamakOuterOperator L t f y

/-- Separated annuli give an exact physical operator identity everywhere.
The derivative supports never overlap and no smoothness outside the physical
patch is needed. -/
theorem tokamak_double_commutator_split (L : Coefficients) (x : V) {r ρ : ℝ}
    (hp : 0 < ρ) (sep : 2*ρ < r) (t : Option (Word 3)) (f : Scalar) (y : V) :
    tokamakDoubleCommutator L x r ρ t f y - tokamakOuterCommutator L x r t f y =
      tokamakInnerCommutator true L x ρ t f y := by
  let c := tokamakRadialCutoff x r
  let d := tokamakAnnularCut true x ρ
  let P := tokamakOuterOperator L t
  change (P (fun z => (c z * d z) * f z) y - (c y*d y)*P f y) -
    (P (fun z => c z * f z) y - c y*P f y) = P (fun z => d z*f z) y - d y*P f y
  by_cases small : cartLength (y-x) < r
  · have near : c =ᶠ[𝓝 y] fun _ => (1:ℝ) := by
      filter_upwards [(length_shift x).continuousAt.eventually_lt (continuousAt_const (y := r)) small] with z hz
      exact (((tokamak_radial_cutoff_values x (by linarith : 0 < r)).2 z).2.2.1 hz.le)
    have prod : (fun z => (c z*d z)*f z) =ᶠ[𝓝 y] fun z => d z*f z := by
      filter_upwards [near] with z hz
      rw [hz,one_mul]
    have ct := constant_germ (f := f) L t (Or.inr rfl) near
    dsimp only [P]
    rw [operator_germ prod L t,ct,near.self_of_nhds,one_mul,sub_self,sub_zero]
  · have big : 2*ρ < cartLength (y-x) := sep.trans_le (le_of_not_gt small)
    have near : d =ᶠ[𝓝 y] fun _ => (1:ℝ) := by
      filter_upwards [(continuousAt_const (y := 2*ρ)).eventually_lt (length_shift x).continuousAt big] with z hz
      simp [d,tokamakAnnularCut,(((tokamak_radial_cutoff_values x hp).2 z).2.2.2 hz.le)]
    have prod : (fun z => (c z*d z)*f z) =ᶠ[𝓝 y] fun z => c z*f z := by
      filter_upwards [near] with z hz
      rw [hz,mul_one]
    have ct := constant_germ (f := f) L t (Or.inr rfl) near
    dsimp only [P]
    rw [operator_germ prod L t,ct,near.self_of_nhds,mul_one,sub_self,sub_self]

/-- The entire three-component inner residual tends to zero for any chosen
physical coefficient array continuous at the axis mark. This form can be used
directly with the coefficients of an independently supplied elliptic patch. -/
theorem strongQS_axis_double_cutoff_residual_limit_for {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (an : a ≠ 0) (rp : 0 < R₂)
    (circle : ∀ y : V, (y ∈ closure Ω ∧ grad ψ y = 0) ↔
      a ⬝ᵥ (y-o) = 0 ∧ (y-o) ⬝ᵥ (y-o) = R₂)
    {x : V} (hx : x ∈ closure Ω) (hc : grad ψ x = 0) (L : Coefficients)
    (sl : ∀ j k, ContinuousAt (L (.second j k)) x) {r : ℝ} (hr : 0 < r)
    (H : ℝ → ℝ) (wh : TokamakInnerWeightBound x H) (b : Fin 3 → Option (Word 3) → ℝ) :
    let f := fun (i : Fin 3) z => corrected (K a o) B p z i
    Tendsto (fun ρ => ∑ i : Fin 3, ∑ t : Option (Word 3), ENNReal.ofReal (b i t) * eLpNorm
      (fun y => Real.exp (H (-Real.log (cartLength (y-x)))) * (tokamakDoubleCommutator L x r ρ t (f i) y -
        tokamakOuterCommutator L x r t (f i) y)) 2 volume) (𝓝[>] 0) (𝓝 0) := by
  intro f
  obtain ⟨_,_,inside,axis,_⟩ := hq.flux.axis
  have mark := inside ((axis x hx).mp hc)
  let U := corrected (K a o) B p
  have su : ContDiffOn ℝ ∞ U Ω := fun y hy => (tokamak_corrected_regular he (subset_closure hy) a o).1.contDiffWithinAt
  obtain ⟨_,flat,_,_⟩ := strongQS_circle_axis_flat_correction ho he hq an rp circle x hx hc
  have ss (i : Fin 3) : ContDiffOn ℝ ∞ (f i) Ω := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).contDiff.comp_contDiffOn su
  have ff (i : Fin 3) (j : ℕ) : iteratedFDeriv ℝ j (f i) x = 0 := by
    let p := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)
    change iteratedFDeriv ℝ j (p ∘ U) x = 0
    rw [p.iteratedFDeriv_comp_left (su.contDiffAt (ho.isOpen.mem_nhds mark)) (order_le j),flat]
    ext v; simp
  let term := fun ρ (i : Fin 3) (t : Option (Word 3)) => ENNReal.ofReal (b i t) * eLpNorm (fun y =>
    Real.exp (H (-Real.log (cartLength (y-x)))) * (tokamakDoubleCommutator L x r ρ t (f i) y -
      tokamakOuterCommutator L x r t (f i) y)) 2 volume
  have each (i : Fin 3) (t : Option (Word 3)) : Tendsto (fun ρ => term ρ i t) (𝓝[>] 0) (𝓝 0) := by
    have first := tokamak_flat_inner_commutator_L2 ho.isOpen mark L sl (ss i) (ff i) true t H wh
    have near : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ < r/2 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hr))
    have wt := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (b i t)) first (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at wt
    apply wt.congr'
    filter_upwards [self_mem_nhdsWithin,near] with ρ hp sep
    dsimp only [term]
    simp only [tokamak_double_commutator_split L x (show 0<ρ from hp) (show 2*ρ<r by linarith) t (f i)]
  have row (i : Fin 3) := tendsto_finset_sum (univ : Finset (Option (Word 3))) (fun t _ => each i t)
  simpa only [sum_const_zero] using tendsto_finset_sum (univ : Finset (Fin 3)) (fun i _ => row i)

/-- Physical sum over the three components and all 41 operator choices.
The same scalar profile provided by the original fourth-order inequality is
used in the two cutoffs and all three equations. The fixed weight is selected
before the inner radius goes to zero. -/
theorem strongQS_axis_double_cutoff_residual_limit {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (an : a ≠ 0) (rp : 0 < R₂)
    (circle : ∀ y : V, (y ∈ closure Ω ∧ grad ψ y = 0) ↔
      a ⬝ᵥ (y-o) = 0 ∧ (y-o) ⬝ᵥ (y-o) = R₂) :
    ∃ α : Scalar, ∀ x ∈ closure Ω, grad ψ x = 0 → ∃ (O : Set V) (K₀ : ℝ),
      IsOpen O ∧ x ∈ O ∧ O ⊆ Ω ∧ 0 < K₀ ∧
      (∀ t, ContDiffOn ℝ ∞ (tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α) t) O) ∧
      (∀ y ∈ O, TokamakFourthOrderBounds B p α y K₀) ∧
      ∀ (r : ℝ), 0 < r → ∀ (H : ℝ → ℝ), TokamakInnerWeightBound x H →
      ∀ b : Fin 3 → Option (Word 3) → ℝ,
        let L := tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α)
        let f := fun (i : Fin 3) z => corrected (K a o) B p z i
        Tendsto (fun ρ => ∑ i : Fin 3, ∑ t : Option (Word 3), ENNReal.ofReal (b i t) * eLpNorm
          (fun y => Real.exp (H (-Real.log (cartLength (y-x)))) *
            (tokamakDoubleCommutator L x r ρ t (f i) y - tokamakOuterCommutator L x r t (f i) y))
          2 volume) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨α,axis⟩ := strongQS_axis_fourth_order_inequality ho he hq
  refine ⟨α,?_⟩
  intro x hx hc
  obtain ⟨_,O,K₀,op,mark,inside,positive,_,cs,patch⟩ := axis x hx hc
  refine ⟨O,K₀,op,mark,inside,positive,cs,fun y hy => (patch y hy).1,?_⟩
  intro r hr H wh b L
  exact strongQS_axis_double_cutoff_residual_limit_for ho he hq an rp circle hx hc L
    (fun j k => ((cs (.second j k)).contDiffAt (op.mem_nhds mark)).continuousAt) hr H wh b

#print axioms tokamak_log_affine_inner_weight
#print axioms tokamak_flat_inner_commutator_L2
#print axioms tokamak_double_commutator_split
#print axioms strongQS_axis_double_cutoff_residual_limit_for
#print axioms strongQS_axis_double_cutoff_residual_limit
end QSR.Target
