import QSR.TokamakScalarCommutator
import QSR.TokamakDivCurlLaplacian
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Cartesian Hessian energy in physical Lebesgue measure by two integrations
by parts. A weight need only be smooth near the support of the compact test. -/
noncomputable section
namespace QSR.TokamakHessianEnergy
open QSR.Target QSR.LocalJet QSR.TokamakScalarCommutator Set MeasureTheory Filter Finset
open scoped ContDiff Topology

abbrev second (i j : Fin 3) (w : Scalar) := cartesianPartial i (cartesianPartial j w)

private theorem smooth_d {w : Scalar} (hw : ContDiff ℝ ∞ w) (i : Fin 3) :
    ContDiff ℝ ∞ (cartesianPartial i w) :=
  (hw.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem compact_d {w : Scalar} (hw : HasCompactSupport w) (i : Fin 3) :
    HasCompactSupport (cartesianPartial i w) := hw.fderiv_apply ℝ (basisVec i)

private theorem int_mul {f g : Scalar} (hf : Continuous f) (hg : Continuous g) (cf : HasCompactSupport f) :
    Integrable (fun x => f x * g x) := (hf.mul hg).integrable_of_hasCompactSupport (cf.mul_right (f' := g))

private theorem by_parts {f g : Scalar} (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g)
    (cf : HasCompactSupport f) (i : Fin 3) :
    (∫ x, f x * cartesianPartial i g x) = - ∫ x, cartesianPartial i f x * g x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (int_mul (smooth_d sf i).continuous sg.continuous (compact_d cf i))
    (int_mul sf.continuous (smooth_d sg i).continuous cf) (int_mul sf.continuous sg.continuous cf)
    (sf.differentiable (by simp)) (sg.differentiable (by simp))

/-- The bilinear component identity uses actual Cartesian derivatives. The
second function is allowed to be noncompact. -/
theorem pair_energy {f g : Scalar} (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g)
    (cf : HasCompactSupport f) (i j : Fin 3) :
    (∫ x, second i j f x * second i j g x) = ∫ x, second i i f x * second j j g x := by
  have first := by_parts (smooth_d (smooth_d sf j) i) (smooth_d sg j) (compact_d (compact_d cf j) i) i
  have last := by_parts (smooth_d (smooth_d sf i) i) (smooth_d sg j) (compact_d (compact_d cf i) i) j
  have commute : cartesianPartial i (second i j f) = cartesianPartial j (second i i f) :=
    funext fun x => cartesian_derivatives_commute isOpen_univ sf.contDiffOn (.second i i) (.first j) (mem_univ x)
  change (∫ x, second i j f x * second i j g x) = -∫ x, cartesianPartial i (second i j f) x * cartesianPartial j g x at first
  rw [commute] at first
  exact first.trans last.symm

private theorem trace_of_smooth {w : Scalar} (hw : ContDiff ℝ ∞ w) (x : V) :
    (∑ i, second i i w x) = tokamakLaplacian w x := by
  apply sum_congr rfl
  intro i _
  exact DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ ℝ (basisVec i)).hasFDerivAt.comp x
    ((hw.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt).fderiv) _

/-- Exact Hilbert–Schmidt Hessian energy equals the energy of the physical
Laplacian, without invoking Fourier transformation. -/
theorem hessian_energy {w : Scalar} (hw : ContDiff ℝ ∞ w) (cw : HasCompactSupport w) :
    (∫ x, ∑ i, ∑ j, (second i j w x)^2) = ∫ x, (tokamakLaplacian w x)^2 := by
  have integr (i j k l : Fin 3) : Integrable (fun x => second i j w x * second k l w x) :=
    int_mul (smooth_d (smooth_d hw j) i).continuous (smooth_d (smooth_d hw l) k).continuous (compact_d (compact_d cw j) i)
  calc
    _ = ∑ i, ∑ j, ∫ x, second i j w x * second i j w x := by
      simp only [pow_two]
      rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => integr i j i j)]
      exact sum_congr rfl fun i _ => integral_finset_sum _ fun j _ => integr i j i j
    _ = ∑ i, ∑ j, ∫ x, second i i w x * second j j w x :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => pair_energy hw hw cw i j
    _ = ∫ x, ∑ i, ∑ j, second i i w x * second j j w x := by
      rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => integr i i j j)]
      exact sum_congr rfl fun i _ => (integral_finset_sum _ fun j _ => integr i i j j).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [← trace_of_smooth hw x, pow_two, sum_mul]
      simp [mul_sum]

/-- The three derivative-of-weight terms in D_i D_j (κw). -/
def weightCorrection (κ w : Scalar) (i j : Fin 3) : Scalar :=
  coefficientTerms (.second i j) κ w

private theorem partial_germ_zero {f : Scalar} {x : V} (h : f =ᶠ[𝓝 x] 0) (i : Fin 3) :
    cartesianPartial i f =ᶠ[𝓝 x] 0 := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  simp [cartesianPartial, hy]

private theorem weight_smooth_product {κ f : Scalar} (sf : ContDiff ℝ ∞ f)
    (localK : ∀ x ∈ tsupport f, ContDiffAt ℝ ∞ κ x) : ContDiff ℝ ∞ (fun x => κ x * f x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport f
  · exact (localK x hx).mul sf.contDiffAt
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hx] with y hy
  simp [hy]

private theorem partial_tsupport (f : Scalar) (i : Fin 3) : tsupport (cartesianPartial i f) ⊆ tsupport f := by
  intro x h
  by_contra outside
  exact (not_mem_tsupport_iff_eventuallyEq.mpr (partial_germ_zero
    (not_mem_tsupport_iff_eventuallyEq.mp outside) i)) h

private theorem partial_mul_at {f g : Scalar} {x : V} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    cartesianPartial i (fun y => f y * g y) x =
    cartesianPartial i f x * g x + f x * cartesianPartial i g x := by
  simp [cartesianPartial, fderiv_mul hf hg]
  ring

theorem weighted_second_product {κ w : Scalar} (sw : ContDiff ℝ ∞ w)
    (localK : ∀ x ∈ tsupport w, ContDiffAt ℝ ∞ κ x) (i j : Fin 3) (x : V) :
    second i j (fun y => κ y * w y) x = κ x * second i j w x + weightCorrection κ w i j x := by
  by_cases hx : x ∈ tsupport w
  · have sk := localK x hx
    have sk1 := sk.of_le (m := 1) (WithTop.coe_le_coe.mpr (show (1 : ℕ∞) ≤ ⊤ from le_top))
    have eq : cartesianPartial j (fun y => κ y * w y) =ᶠ[𝓝 x]
        fun y => cartesianPartial j κ y * w y + κ y * cartesianPartial j w y := by
      filter_upwards [sk1.eventually (by simp)] with y hy
      exact partial_mul_at (hy.differentiableAt le_rfl) (sw.differentiable (by simp) y) j
    have dk := sk.differentiableAt (by simp)
    have dw := sw.differentiable (by simp) x
    have dkj : DifferentiableAt ℝ (cartesianPartial j κ) x :=
      ((sk.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
    have dwj := (smooth_d sw j).differentiable (by simp) x
    have move := DFunLike.congr_fun (eq.fderiv_eq (𝕜 := ℝ)) (basisVec i)
    change second i j (fun y => κ y * w y) x = cartesianPartial i _ x at move
    rw [move]
    have plus : cartesianPartial i (fun y => cartesianPartial j κ y * w y + κ y * cartesianPartial j w y) x =
        cartesianPartial i (fun y => cartesianPartial j κ y * w y) x +
        cartesianPartial i (fun y => κ y * cartesianPartial j w y) x :=
      DFunLike.congr_fun (fderiv_add (dkj.mul dw) (dk.mul dwj)) (basisVec i)
    rw [plus]
    rw [partial_mul_at dkj dw, partial_mul_at dk dwj]
    unfold weightCorrection coefficientTerms
    dsimp only [second, cartesianPartial]
    ring
  have w0 := not_mem_tsupport_iff_eventuallyEq.mp hx
  have h0 : (fun y => κ y * w y) =ᶠ[𝓝 x] 0 := w0.mono fun y hy => by simp [hy]
  simp [second,weightCorrection,coefficientTerms,(partial_germ_zero (partial_germ_zero h0 j) i).self_of_nhds,
    (partial_germ_zero (partial_germ_zero w0 j) i).self_of_nhds,
    (partial_germ_zero w0 i).self_of_nhds,(partial_germ_zero w0 j).self_of_nhds,w0.self_of_nhds]

private structure Test (f : Scalar) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

private theorem Test.sub {a b : Scalar} (ha : Test a) (hb : Test b) : Test (fun x => a x - b x) :=
  ⟨ha.smooth.sub hb.smooth, by
    rw [hasCompactSupport_iff_eventuallyEq]
    filter_upwards [hasCompactSupport_iff_eventuallyEq.mp ha.compact,hasCompactSupport_iff_eventuallyEq.mp hb.compact]
      with x ax bx
    simp [ax,bx]⟩

private theorem Test.add {a b : Scalar} (ha : Test a) (hb : Test b) : Test (fun x => a x + b x) :=
  ⟨ha.smooth.add hb.smooth, ha.compact.add hb.compact⟩

private theorem Test.d {a : Scalar} (ha : Test a) (i : Fin 3) : Test (cartesianPartial i a) :=
  ⟨smooth_d ha.smooth i,compact_d ha.compact i⟩

private theorem Test.sq {a : Scalar} (ha : Test a) : Test (fun x => a x^2) :=
  ⟨ha.smooth.pow _, by simpa only [pow_two] using ha.compact.mul_right (f' := a)⟩

private theorem Test.integrable {a : Scalar} (ha : Test a) : Integrable a :=
  ha.smooth.continuous.integrable_of_hasCompactSupport ha.compact

private theorem sum_test {a : Fin 3 → Scalar} (ha : ∀ i, Test (a i)) : Test (fun x => ∑ i, a i x) := by
  simp only [Fin.sum_univ_three]
  exact ((ha 0).add (ha 1)).add (ha 2)

private def squareSum (a : Fin 3 → Fin 3 → Scalar) (x : V) := ∑ i, ∑ j, a i j x ^ 2

private theorem square_sum_test {a : Fin 3 → Fin 3 → Scalar} (h : ∀ i j, Test (a i j)) :
    Test (squareSum a) := sum_test fun i => sum_test fun j => (h i j).sq

/-- Weighted recovery of all nine true Hessian entries, retaining the exact
first and second derivatives of a weight that may be singular off the support. -/
theorem weighted_hessian_recovery {κ w : Scalar} (sw : ContDiff ℝ ∞ w) (cw : HasCompactSupport w)
    (localK : ∀ x ∈ tsupport w, ContDiffAt ℝ ∞ κ x) :
    (∫ x, ∑ i, ∑ j, (κ x * second i j w x)^2) ≤
      4*(∫ x, (κ x * tokamakLaplacian w x)^2) +
      4*(∫ x, (∑ i, weightCorrection κ w i i x)^2) +
      2*(∫ x, ∑ i, ∑ j, (weightCorrection κ w i j x)^2) := by
  let v : Scalar := fun x => κ x * w x
  let a := fun (i j : Fin 3) (x : V) => κ x * second i j w x
  let b := fun (i j : Fin 3) => second i j v
  let c := weightCorrection κ w
  let tr := fun (F : Fin 3 → Fin 3 → Scalar) (x : V) => ∑ i, F i i x
  have hv : Test v := ⟨weight_smooth_product sw localK, cw.mul_left⟩
  have ha (i j : Fin 3) : Test (a i j) :=
    ⟨weight_smooth_product (smooth_d (smooth_d sw j) i) (fun x hx => localK x
      (partial_tsupport w j (partial_tsupport _ i hx))), (compact_d (compact_d cw j) i).mul_left⟩
  have hb (i j : Fin 3) : Test (b i j) := (hv.d j).d i
  have rule (i j : Fin 3) (x : V) : b i j x = a i j x + c i j x := weighted_second_product sw localK i j x
  have hc (i j : Fin 3) : Test (c i j) := by
    have eq : c i j = fun x => b i j x - a i j x := funext fun x => by rw [rule]; ring
    rw [eq]
    exact (hb i j).sub (ha i j)
  have ta : Test (tr a) := sum_test fun i => ha i i
  have tb : Test (tr b) := sum_test fun i => hb i i
  have tc : Test (tr c) := sum_test fun i => hc i i
  have atSquare (x : V) : squareSum a x ≤ 2 * squareSum b x + 2 * squareSum c x := by
    simp only [squareSum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    rw [rule]
    nlinarith [sq_nonneg (a i j x + 2 * c i j x)]
  have combined : (∫ x, squareSum a x) ≤ 2*(∫ x, squareSum b x)+2*(∫ x, squareSum c x) := by
    have h := integral_mono (square_sum_test ha).integrable
      (((square_sum_test hb).integrable.const_mul 2).add ((square_sum_test hc).integrable.const_mul 2)) atSquare
    simpa only [Pi.add_apply,integral_add ((square_sum_test hb).integrable.const_mul 2)
      ((square_sum_test hc).integrable.const_mul 2),integral_const_mul] using h
  have energy : (∫ x, squareSum b x) = ∫ x, (tr b x)^2 := by
    simpa only [squareSum,b,tr,trace_of_smooth hv.smooth] using hessian_energy hv.smooth hv.compact
  have tracePoint (x : V) : (tr b x)^2 ≤ 2*(tr a x)^2 + 2*(tr c x)^2 := by
    have eq : tr b x = tr a x + tr c x := by simp only [tr,rule,sum_add_distrib]
    rw [eq]
    nlinarith [sq_nonneg (tr a x - tr c x)]
  have traceBound : (∫ x, (tr b x)^2) ≤ 2*(∫ x, (tr a x)^2) + 2*(∫ x, (tr c x)^2) := by
    have h := integral_mono tb.sq.integrable ((ta.sq.integrable.const_mul 2).add (tc.sq.integrable.const_mul 2)) tracePoint
    simpa only [Pi.add_apply,integral_add (ta.sq.integrable.const_mul 2) (tc.sq.integrable.const_mul 2), integral_const_mul] using h
  have diag (x : V) : tr a x = κ x * tokamakLaplacian w x := by
    simp only [tr,a,← mul_sum,trace_of_smooth sw]
  change (∫ x, squareSum a x) ≤ 4*(∫ x, (κ x * tokamakLaplacian w x)^2) +
    4*(∫ x, (tr c x)^2) + 2*(∫ x, squareSum c x)
  simp_rw [← diag]
  rw [energy] at combined
  linarith only [combined, traceBound]

#print axioms pair_energy
#print axioms hessian_energy
#print axioms weighted_second_product
#print axioms weighted_hessian_recovery
end QSR.TokamakHessianEnergy
