import QSR.Release2.circle_front_linear.wiener_product
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Calculus.SmoothSeries

noncomputable section
namespace QSR.MagneticWiener
open UnitAddTorus Complex MeasureTheory
attribute [local instance] Real.fact_zero_lt_one
local instance release2_circle_front_linear_wiener_evaluation_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance release2_circle_front_linear_wiener_evaluation_2 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
open private coefficient_norm l1_summable norm_l1 summandIndices from QSR.Release2.circle_front_linear.wiener_product
abbrev Torus := UnitAddTorus (Fin 3)

private theorem character_norm (k : Freq) (p : Torus) : ‖mFourier k p‖=1 := by
  simp [mFourier, fourier_apply, norm_prod, Circle.norm_coe]

private def term (W : Freq→ℝ) (x : FourierL1) (p : Torus) (k : Freq) : ℂ :=
  coefficient W x k * mFourier k p

private theorem term_bound {W : Freq→ℝ} (ow : ∀ k, 1≤W k) (x : FourierL1) (p : Torus) (k : Freq) :
    ‖term W x p k‖≤‖x k‖ := by
  rw [term,norm_mul,character_norm,mul_one,← coefficient_norm ow]
  exact le_mul_of_one_le_left (norm_nonneg _) (ow k)

private theorem term_summable {W : Freq→ℝ} (ow : ∀ k, 1≤W k) (x : FourierL1) (p : Torus) :
    Summable (fun k => ‖term W x p k‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (term_bound ow x p) (l1_summable x)

private def evaluateLinear (W : Freq→ℝ) (ow : ∀ k, 1≤W k) (p : Torus) : FourierL1 →ₗ[ℂ] ℂ where
  toFun x := ∑' k, term W x p k
  map_add' x y := by
    rw [← (term_summable ow x p).of_norm.tsum_add (term_summable ow y p).of_norm]
    exact tsum_congr fun k => by simp [term,coefficient,add_div,add_mul]
  map_smul' c x := by
    change _=c*_
    rw [← tsum_mul_left]
    exact tsum_congr fun k => by simp [term,coefficient]; ring

def evaluateCLM (W : Freq→ℝ) (ow : ∀ k, 1≤W k) (p : Torus) : FourierL1 →L[ℂ] ℂ :=
  (evaluateLinear W ow p).mkContinuous 1 fun x => by
    rw [one_mul,norm_l1]
    exact (norm_tsum_le_tsum_norm (term_summable ow x p)).trans
      ((term_summable ow x p).tsum_le_tsum (term_bound ow x p) (l1_summable x))

theorem evaluate_norm (W : Freq→ℝ) (ow : ∀ k, 1≤W k) (p : Torus) :
    ‖evaluateCLM W ow p‖≤1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem evaluate_true_coefficients {W : Freq→ℝ} (ow : ∀ k, 1≤W k) (x : FourierL1)
    (f : C(Torus, ℂ)) (coeffs : ∀ k, coefficient W x k=mFourierCoeff f k) (p : Torus) :
    evaluateCLM W ow p x=f p := by
  have summable : Summable (mFourierCoeff f) := by
    apply Summable.of_norm
    simpa only [term,norm_mul,character_norm,mul_one,coeffs] using term_summable ow x p
  change (∑' k, coefficient W x k * mFourier k p)=_
  simp_rw [coeffs]
  exact (hasSum_mFourier_series_apply_of_summable summable p).tsum_eq

theorem evaluate_product {W : Freq→ℝ} (ow : ∀ k, 1≤W k) (sub : ∀ k j, W k≤W j*W (k-j))
    (p : Torus) (x y : FourierL1) :
    evaluateCLM W ow p (productCLM W ow sub x y)=evaluateCLM W ow p x*evaluateCLM W ow p y := by
  let f := term W x p
  let g := term W y p
  have hf := term_summable ow x p
  have hg := term_summable ow y p
  have h := summable_mul_of_summable_norm hf hg
  have shifted : Summable (fun q : Freq×Freq => f q.2*g (q.1-q.2)) := summandIndices.summable_iff.mpr h
  have char (k j : Freq) : mFourier k p=mFourier j p*mFourier (k-j) p := by
    rw [← mFourier_add,add_sub_cancel]
  change (∑' k, term W _ p k)=(∑' j, f j)*(∑' l, g l)
  rw [hf.of_norm.tsum_mul_tsum hg.of_norm h,← summandIndices.tsum_eq (fun q : Freq×Freq => f q.1*g q.2)]
  change _=∑' q : Freq×Freq, f q.2*g (q.1-q.2)
  rw [shifted.tsum_prod]
  apply tsum_congr
  intro k
  simp only [term,productCLM_coefficient,← tsum_mul_right]
  apply tsum_congr
  intro j
  rw [char k j]
  dsimp [f,g,term]
  ring

private theorem uniform_terms {W : Freq→ℝ} (ow : ∀ k, 1≤W k) (x : FourierL1) :
    Summable (fun k => coefficient W x k • mFourier k) := by
  apply Summable.of_norm
  have each (k : Freq) : ‖coefficient W x k • mFourier k‖ = ‖term W x (0:Torus) k‖ := by
    rw [norm_smul, mFourier_norm, term, norm_mul, character_norm]
  simpa only [each] using term_summable ow x (0:Torus)

private def synthesis (W : Freq→ℝ) (x : FourierL1) : C(Torus,ℂ) := ∑' k, coefficient W x k • mFourier k

private theorem synthesis_value {W : Freq→ℝ} (ow : ∀ k, 1≤W k) (x : FourierL1) (p : Torus) :
    synthesis W x p=evaluateCLM W ow p x := by
  exact ((ContinuousMap.evalCLM ℂ p).hasSum (uniform_terms ow x).hasSum).tsum_eq.symm

theorem coefficient_of_evaluation {W : Freq→ℝ} (ow : ∀ k, 1≤W k) (x : FourierL1) (k : Freq) :
    mFourierCoeff (fun p => evaluateCLM W ow p x) k=coefficient W x k := by
  let extract := (innerSL ℂ (mFourierLp 2 k)).comp (ContinuousMap.toLp (E := ℂ) 2 MeasureTheory.volume ℂ)
  have formula (f : C(Torus,ℂ)) : extract f=mFourierCoeff f k := by
    rw [← mFourierCoeff_toLp, ← mFourierBasis_repr, HilbertBasis.repr_apply_apply]
    simp [extract]
  have orth (j : Freq) : extract (mFourier j) = if k=j then 1 else 0 :=
    orthonormal_iff_ite.mp orthonormal_mFourier k j
  have sum := (extract.hasSum (uniform_terms ow x).hasSum).tsum_eq
  simp only [map_smul,orth,smul_eq_mul,mul_ite,mul_one,mul_zero] at sum
  have actual : (fun p => evaluateCLM W ow p x) = (synthesis W x : Torus→ℂ) :=
    funext fun p => (synthesis_value ow x p).symm
  rw [actual,← formula]
  unfold synthesis
  rw [← sum]
  change (∑' j : Freq, if k=j then coefficient W x j else 0)=coefficient W x k
  exact (tsum_eq_single k (fun j hj => if_neg hj.symm)).trans (if_pos rfl)

theorem evaluation_injective {W : Freq→ℝ} (ow : ∀ k, 1≤W k) {x y : FourierL1}
    (same : ∀ p, evaluateCLM W ow p x=evaluateCLM W ow p y) : x=y := by
  apply lp.ext
  funext k
  have eqn := congrArg (fun f : Torus→ℂ => mFourierCoeff f k) (funext same)
  dsimp only at eqn
  rw [coefficient_of_evaluation,coefficient_of_evaluation] at eqn
  exact (div_left_inj' (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (ow k)).ne')).mp eqn

/-- Real physical coordinates (period 2π) lifted to mathlib's unit torus. -/
def physicalPoint (x : Fin 3→ℝ) : Torus := fun i => ((x i/(2*Real.pi):ℝ) : UnitAddCircle)

def physicalLine (x : Fin 3→ℝ) (i : Fin 3) (s : ℝ) : Torus :=
  physicalPoint (fun j => x j + if j=i then s else 0)

private theorem lifted_single (n : ℤ) (x : ℝ) :
    fourier n ((x/(2*Real.pi):ℝ) : UnitAddCircle) = exp (I*(n:ℂ)*(x:ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring

private theorem phase_on_line (k : Freq) (x : Fin 3→ℝ) (i : Fin 3) (s : ℝ) :
    mFourier k (physicalLine x i s)=mFourier k (physicalPoint x)*exp (I*(k i:ℂ)*(s:ℂ)) := by
  change (∏ j, fourier (k j) (((x j + if j=i then s else 0)/(2*Real.pi):ℝ) : UnitAddCircle)) =
    (∏ j, fourier (k j) ((x j/(2*Real.pi):ℝ) : UnitAddCircle)) * _
  simp_rw [lifted_single,Complex.ofReal_add,mul_add,Complex.exp_add]
  rw [Finset.prod_mul_distrib]
  congr 1
  have select (j : Fin 3) : exp (I*(k j:ℂ)*((if j=i then s else 0:ℝ):ℂ)) =
      if j=i then exp (I*(k i:ℂ)*(s:ℂ)) else 1 := by split_ifs with eq <;> simp_all
  simp [select]

private theorem phase_deriv (k : Freq) (x : Fin 3→ℝ) (i : Fin 3) (s : ℝ) :
    HasDerivAt (fun t => mFourier k (physicalLine x i t))
      (I*(k i:ℂ)*mFourier k (physicalLine x i s)) s := by
  simp_rw [phase_on_line]
  have cd := (((hasDerivAt_id (s:ℂ)).const_mul (I*(k i:ℂ))).cexp.comp_ofReal).const_mul
    (mFourier k (physicalPoint x))
  convert cd using 1
  dsimp
  ring

/-- The encoded multiplier is the real derivative along an actual physical
coordinate line, with the exact scale from the 2π torus to the unit torus. -/
theorem evaluate_physical_derivative (x : FourierL1) (p : Fin 3→ℝ) (i : Fin 3) (s : ℝ) :
    HasDerivAt (fun t => evaluateCLM weight weight_one_le (physicalLine p i t) x)
      (evaluateCLM (fun _ => 1) (fun _ => le_rfl) (physicalLine p i s) (derivativeCLM i x)) s := by
  let F := fun k t => term weight x (physicalLine p i t) k
  let G := fun k t => term (fun _ => 1) (derivativeCLM i x) (physicalLine p i t) k
  have hder (k : Freq) (t : ℝ) : HasDerivAt (F k) (G k t) t := by
    convert (phase_deriv k p i t).const_mul (coefficient weight x k) using 1
    simp only [G,term,coefficient,Complex.ofReal_one,div_one,derivativeCLM_coefficient]
    ring
  exact hasDerivAt_tsum (l1_summable (derivativeCLM i x)) hder
    (fun k t => term_bound (fun _ => le_rfl) (derivativeCLM i x) (physicalLine p i t) k)
    (y₀ := (0:ℝ)) (term_summable weight_one_le x (physicalLine p i 0)).of_norm s

#print axioms coefficient_of_evaluation
#print axioms evaluation_injective
#print axioms evaluate_norm
#print axioms evaluate_true_coefficients
#print axioms evaluate_product
#print axioms evaluate_physical_derivative
end QSR.MagneticWiener
