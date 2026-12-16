import Cost22

/-! Use the sign of the principal coefficient before applying Young's
inequality. Multiplying by d t leaves a unit coefficient on the forcing. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.Target QSR.LocalJet QSR.FrontCarleman QSR.RotationVariation QSR.Weighted
open QSR.TransverseFlux QSR.TokamakMeridionalObstruction QSR.GradedFront
open Set Filter MeasureTheory
open scoped Topology ContDiff
set_option maxHeartbeats 1100000

theorem gain_young {d t η w A : ℝ} (hd : 0 < d) (ht : 0 ≤ t)
    (sg : η = 1 ∨ η = -1) (hw : 0 ≤ w) (low : 2*d*t ≤ η*A) (x z : ℝ) :
    d^2*t^2 * (w*x^2) ≤ d*t*η * (w*(A*x^2-2*x*z)) + w*z^2 := by
  have s : η^2 = 1 := by rcases sg with e|e <;> simp [e]
  have a := mul_le_mul_of_nonneg_right low (mul_nonneg (mul_nonneg hd.le ht) (sq_nonneg x))
  have b := sq_nonneg (d*t*x-η*z)
  have u : d^2*t^2*x^2 ≤ d*t*η*(A*x^2-2*x*z)+z^2 := by
    linear_combination a + b + z^2 * s
  linear_combination w * u

theorem gain_restore {A d : ℝ} (hd : 0 < d) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ t X Y : ℝ, 0 ≤ t → 0 ≤ Y →
      d^2*t^2*X ≤ d*t*A+Y → t^2*X ≤ c*(t+Y) := by
  let c := max 1 (max (d*A/d^2) (1/d^2))
  have p : 0 < d^2 := pow_pos hd 2
  have h₁ : d*A ≤ c*d^2 := (div_le_iff₀ p).mp ((le_max_left ..).trans (le_max_right ..))
  have h₂ : 1 ≤ c*d^2 := (div_le_iff₀ p).mp ((le_max_right ..).trans (le_max_right ..))
  refine ⟨c,le_max_left ..,?_⟩
  intro t X Y ht hy e
  apply le_of_mul_le_mul_left _ p
  linear_combination e + t*h₁ + Y*h₂

theorem gain_int {L : Set V} (cmp : IsCompact L) {f : Scalar} (cf : ContinuousOn f L)
    (q χ : Smooth) (b t : ℝ) :
    IntegrableOn (density (tag q b) χ.value f t) L volume := by
  exact ((((exp_tag_smooth q t b).continuous.continuousOn).mul
    (χ.regular.continuous.continuousOn.pow 2)).mul (cf.pow 2)).integrableOn_compact cmp

theorem gain_comparison {L : Set V} {f g v : Scalar} {q χ : Smooth} {b d t η : ℝ}
    (cmp : IsCompact L) (cf : ContinuousOn f L) (cg : ContinuousOn g L)
    (iv : IntegrableOn v L volume)
    (le : ∀ x ∈ L, d^2*t^2 * density (tag q b) χ.value f t x ≤
      d*t*η * v x + density (tag q b) χ.value g t x) :
    d^2*t^2 * cost L q χ b t f ≤ d*t*η * (∫ x in L, v x) + cost L q χ b t g := by
  have h := setIntegral_mono_on ((gain_int cmp cf q χ b t).const_mul (d^2*t^2))
    ((iv.const_mul (d*t*η)).add (gain_int cmp cg q χ b t)) cmp.measurableSet le
  simp only [Pi.add_apply] at h
  rw [integral_add (iv.const_mul (d*t*η)) (gain_int cmp cg q χ b t),integral_const_mul,
    integral_const_mul] at h
  exact h

end QSR.DC.Rate
