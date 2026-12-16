import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A signed multiplier estimate on a translated compact slice.
The transport derivative only has to exist in the magnetic direction. -/
noncomputable section
namespace QSR.Slice
open MeasureTheory Filter Set
open scoped Topology

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] {μ : Measure G} [IsProbabilityMeasure μ]
    {D δ E : G → ℝ} {m T : ℝ}

def sq (μ : Measure G) (D : G → ℝ) := ∫ y, (D y)^2 ∂μ

theorem intC {f : G → ℝ} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

omit [TopologicalSpace G] [CompactSpace G] [BorelSpace G] in
theorem sq_pos (μ : Measure G) (D : G → ℝ) : 0 ≤ sq μ D :=
  integral_nonneg (fun _ => sq_nonneg _)

variable [AddCommGroup G] [IsTopologicalAddGroup G] [SecondCountableTopology G]
    [μ.IsAddRightInvariant] {B : ℝ → G}

def corr (μ : Measure G) (D δ : G → ℝ) (a : G) :=
  ∫ y, D y * δ (y+a) ∂μ

theorem zero_average (hd : Continuous D) (hf : Continuous δ) (hz : ∫ y, δ y ∂μ = 0) :
    Integrable (corr μ D δ) μ ∧ ∫ a, corr μ D δ a ∂μ = 0 := by
  let F (a y : G) := D y * δ (y+a)
  have hc : Continuous (Function.uncurry F) :=
    (hd.comp continuous_snd).mul (hf.comp (continuous_snd.add continuous_fst))
  have hi : Integrable (Function.uncurry F) (μ.prod μ) := intC hc
  refine ⟨hi.integral_prod_left,?_⟩
  change (∫ a, ∫ y, F a y ∂μ ∂μ) = 0
  rw [integral_integral_swap hi]
  have h (y : G) : (∫ a, F a y ∂μ) = 0 := by
    simp only [F,integral_const_mul]
    rw [show (fun a => δ (y+a)) = fun a => δ (a+y) by ext; rw [add_comm],
      integral_add_right_eq_self,hz,mul_zero]
  simp_rw [h]
  exact integral_zero _ _

omit [SecondCountableTopology G] in
theorem corr_deriv (μ : Measure G) [IsProbabilityMeasure μ] (hd : Continuous D)
    (hf : Continuous δ) (he : Continuous E)
    (diff : ∀ y t, HasDerivAt (fun x => δ (y+B x)) (E (y+B t)) t) (t : ℝ) :
    HasDerivAt (fun r => corr μ D δ (B r)) (corr μ D E (B t)) t := by
  obtain ⟨c,hc⟩ := isCompact_univ.exists_bound_of_continuousOn he.continuousOn
  have f (r : ℝ) := hd.mul (hf.comp (continuous_id.add (continuous_const (y:=B r))))
  have g (r : ℝ) := hd.mul (he.comp (continuous_id.add (continuous_const (y:=B r))))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ)
    (F:=fun r y => D y * δ (y+B r)) (F':=fun r y => D y * E (y+B r))
    (bound:=fun y => ‖D y‖ * c) zero_lt_one
    (Eventually.of_forall fun r => (f r).aestronglyMeasurable) (intC (f t))
    (g t).aestronglyMeasurable (Eventually.of_forall fun y r _ => ?_)
    (intC (hd.norm.mul continuous_const)) (Eventually.of_forall fun y r _ => ?_)).2
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hc _ (mem_univ _)) (norm_nonneg _)
  · exact (diff y r).const_mul (D y)

omit [SecondCountableTopology G] in
theorem corr_change (hd : Continuous D) (hf : Continuous δ) (he : Continuous E)
    (diff : ∀ y t, HasDerivAt (fun x => δ (y+B x)) (E (y+B t)) t)
    (μ : Measure G) [IsProbabilityMeasure μ] (t : ℝ) :
    ∃ r, corr μ D δ (B t) - corr μ D δ (B 0) = t * corr μ D E (B r) := by
  let J (x : ℝ) := corr μ D δ (B (x*t))
  let H (x : ℝ) := corr μ D E (B (x*t)) * t
  have der (x : ℝ) : HasDerivAt J (H x) x := by
    simpa only [one_mul] using (corr_deriv μ hd hf he diff (x*t)).comp x ((hasDerivAt_id' x).mul_const t)
  have h : Continuous J := continuous_iff_continuousAt.mpr fun x => (der x).continuousAt
  obtain ⟨x,_,r⟩ := exists_hasDerivAt_eq_slope J H zero_lt_one h.continuousOn fun x _ => der x
  refine ⟨x*t,?_⟩
  simpa only [J,H,one_mul,zero_mul,sub_zero,div_one,mul_comm t] using r.symm

omit [SecondCountableTopology G] in
theorem young_shift (hd : Continuous D) (he : Continuous E)
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
    (a : G) (hm : 0 ≤ m) {t : ℝ} (ht : |t| ≤ T) :
    4*m * |t * corr μ D E a| ≤ m^2 * sq μ D + 4*T^2 * sq μ E := by
  have tn := (abs_nonneg _).trans ht
  let f := fun y => D y * E (y+a)
  have hf : Continuous f := hd.mul (he.comp (continuous_id.add continuous_const))
  have ha : Continuous (fun y => E (y+a)^2) := (he.comp (continuous_id.add continuous_const)).pow 2
  rw [abs_mul,← mul_assoc]
  calc
    _ ≤ 4*m*T * ∫ y, |f y| ∂μ := mul_le_mul
      (mul_le_mul_of_nonneg_left ht (by positivity))
      (abs_integral_le_integral_abs) (abs_nonneg _) (by positivity)
    _ ≤ ∫ y, m^2*(D y)^2 + 4*T^2*E (y+a)^2 ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono (intC (continuous_const.mul hf.abs))
        (intC ((continuous_const.mul (hd.pow 2)).add (continuous_const.mul ha))) fun y => ?_
      dsimp [f]
      rw [abs_mul]
      nlinarith only [sq_nonneg (m*|D y| - 2*T*|E (y+a)|),
        congrArg (fun x : ℝ => m^2*x) (sq_abs (D y)),
        congrArg (fun x : ℝ => 4*T^2*x) (sq_abs (E (y+a)))]
    _ = _ := by
      rw [integral_add (intC (continuous_const.mul (hd.pow 2))) (intC (continuous_const.mul ha)),
        integral_const_mul,integral_const_mul, integral_add_right_eq_self (fun y => E y ^ 2)]
      rfl

/-- Every angular shift can be realized modulo the D-stabilizer at bounded magnetic time. -/
def Reach (D : G → ℝ) (B : ℝ → G) (T : ℝ) : Prop :=
  ∀ a, ∃ t, |t| ≤ T ∧ ∀ y, D (y + (a-B t)) = D y

theorem correlation_bound (hd : Continuous D) (hf : Continuous δ) (he : Continuous E)
    (hz : ∫ y, δ y ∂μ = 0) (hb : B 0 = 0)
    (diff : ∀ y t, HasDerivAt (fun x => δ (y+B x)) (E (y+B t)) t)
    (r : Reach D B T) (hm : 0 ≤ m) :
    4*m * |∫ y, D y * δ y ∂μ| ≤ m^2 * sq μ D + 4*T^2 * sq μ E := by
  have step (a : G) : 4*m * |corr μ D δ a - corr μ D δ 0| ≤ m^2 * sq μ D + 4*T^2 * sq μ E := by
    obtain ⟨t,ht,d⟩ := r a
    have e : corr μ D δ (B t) = corr μ D δ a := by
      unfold corr
      rw [← integral_add_right_eq_self _ (a-B t)]
      simp only [d,add_assoc,sub_add_cancel]
    obtain ⟨w,hw⟩ := corr_change hd hf he diff μ t
    rw [hb,e] at hw
    rw [hw]
    exact young_shift hd he μ (B w) hm ht
  obtain ⟨hi,zero⟩ := zero_average hd hf hz
  have hdif := hi.sub (integrable_const (corr μ D δ 0))
  have iden : |∫ y, D y * δ y ∂μ| = |∫ a, corr μ D δ a - corr μ D δ 0 ∂μ| := by
    rw [integral_sub hi (integrable_const _),zero]
    simp [corr]
  rw [iden]
  refine le_trans (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (by positivity)) ?_
  rw [← integral_const_mul]
  simpa using integral_mono (μ:=μ) (hdif.abs.const_mul (4*m))
    (integrable_const (m^2 * sq μ D + 4*T^2 * sq μ E)) step

end QSR.Slice
