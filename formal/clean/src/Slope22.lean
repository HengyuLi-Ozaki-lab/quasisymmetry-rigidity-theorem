import Cost22

/-! Localizing the first-order forcing. The high-weight part uses the actual
derivative of χU in the field Carleman estimate. The complementary part
costs only the unweighted energy of the quantity being estimated. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.LocalJet QSR.Target QSR.FrontCarleman QSR.Weighted MeasureTheory Set
open scoped ContDiff Topology
set_option maxHeartbeats 1400000

variable {L : Set V} {χ q : Smooth} {b c : ℝ} {U : Target.Field} {f : Scalar}

def slopeDensity (t : ℝ) (cut : Cut L U χ q b) (x : V) : ℝ :=
  factor t b * ∑ j : Idx, ∑ i : Idx, val t q (variation cut.test j i) x

theorem slope_nonneg (t : ℝ) (cut : Cut L U χ q b) : 0 ≤ slopeEnergy t cut :=
  mul_nonneg (factor_pos ..).le (Finset.sum_nonneg fun _ _ => sumPos ..)

theorem slopeDensity_nonneg (t : ℝ) (cut : Cut L U χ q b) (x : V) :
    0 ≤ slopeDensity t cut x :=
  mul_nonneg (factor_pos ..).le
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem slope_integral (cut : Cut L U χ q b) (k : IsCompact L) (t : ℝ) :
    IntegrableOn (slopeDensity t cut) L volume ∧
      (∫ x in L, slopeDensity t cut x) = slopeEnergy t cut := by
  have sm (j i : Idx) : Small L (variation cut.test j i) := (cut.small j).diff i
  have hi (j i : Idx) : IntegrableOn (val t q (variation cut.test j i)) L volume :=
    (val_int t q ((sm j i).cs k)).integrableOn
  have row (j : Idx) :
      IntegrableOn (fun x => ∑ i : Idx, val t q (variation cut.test j i) x) L volume :=
    integrable_finset_sum _ (fun i _ => hi j i)
  refine ⟨(integrable_finset_sum _ (fun j _ => row j)).const_mul _,?_⟩
  unfold slopeDensity slopeEnergy fieldMass sumMass
  rw [integral_const_mul,integral_finset_sum _ (fun j _ => row j)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finset_sum _ (fun i _ => hi j i)]
  exact Finset.sum_congr rfl (fun i _ => (mass_local (sm j i) q t).symm)

theorem slope_high (cut : Cut L U χ q b) (t : ℝ) {x : V} (hx : x ∈ L) (hp : b < q x) :
    slopeDensity t cut x = Real.exp (t * tag q b x) * (χ x)^2 * jetSq U x := by
  unfold slopeDensity jetSq
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum,val,shift_identity]
  simp only [variation,cut.derivative hx hp,mul_pow,mul_assoc]

theorem slope_cost_int (k : IsCompact L) (cf : ContinuousOn f L) (q χ : Smooth) (b t : ℝ) :
    IntegrableOn (density (tag q b) χ.value f t) L volume := by
  exact (((exp_tag_smooth q t b).continuous.continuousOn.mul
    (χ.regular.continuous.continuousOn.pow 2)).mul (cf.pow 2)).integrableOn_compact k

theorem cost_amplitude (cut : Cut L U χ q b) (k : IsCompact L) (cf : ContinuousOn f L)
    (point : ∀ x ∈ L, f x ^ 2 ≤ c * ‖U x‖ ^ 2) (t : ℝ) :
    cost L q χ b t f ≤ c * cost L q χ b t (fun x => ‖U x‖) := by
  have cu : ContinuousOn U L := fun x hx => (cut.smooth x hx).continuousAt.continuousWithinAt
  unfold cost Weighted.energy
  rw [← integral_const_mul]
  apply setIntegral_mono_on (slope_cost_int k cf q χ b t)
    ((slope_cost_int k cu.norm q χ b t).const_mul _) k.measurableSet
  intro x hx
  unfold Weighted.density
  rw [mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (point x hx) (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))

theorem slope_compare (cut : Cut L U χ q b) (hc : 0 ≤ c)
    (point : ∀ x ∈ L, f x ^ 2 ≤ c * (‖U x‖ ^ 2 + jetSq U x))
    {t : ℝ} (ht : 0 ≤ t) {x : V} (hx : x ∈ L) :
    density (tag q b) χ.value f t x ≤
      c * (density (tag q b) χ.value (fun x => ‖U x‖) t x + slopeDensity t cut x) +
      density (tag q b) χ.value f 0 x := by
  by_cases hp : b < q x
  · apply le_add_of_le_of_nonneg _ (density_nonneg 0 x)
    rw [slope_high cut t hx hp,Weighted.density,Weighted.density,← mul_add,mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (point x hx) (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  · apply le_add_of_nonneg_of_le
      (mul_nonneg hc (add_nonneg (density_nonneg t x) (slopeDensity_nonneg t cut x)))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right ht (by unfold tag; linarith)))
      (sq_nonneg _)) (sq_nonneg _)

theorem cost_slope_exact (cut : Cut L U χ q b) (k : IsCompact L) (cf : ContinuousOn f L)
    (hc : 0 ≤ c) (point : ∀ x ∈ L, f x ^ 2 ≤ c * (‖U x‖ ^ 2 + jetSq U x))
    {t : ℝ} (ht : 0 ≤ t) :
    cost L q χ b t f ≤ c * (cost L q χ b t (fun x => ‖U x‖) + slopeEnergy t cut) +
      cost L q χ b 0 f := by
  have cu : ContinuousOn U L := fun x hx => (cut.smooth x hx).continuousAt.continuousWithinAt
  have iu := slope_cost_int k cu.norm q χ b t
  have i0 := slope_cost_int k cf q χ b 0
  obtain ⟨is,eq⟩ := slope_integral cut k t
  unfold cost Weighted.energy
  rw [← eq,← integral_add iu is,← integral_const_mul]
  erw [← integral_add ((iu.add is).const_mul c) i0]
  exact setIntegral_mono_on (slope_cost_int k cf q χ b t) (((iu.add is).const_mul c).add i0)
    k.measurableSet (fun x hx => slope_compare cut hc point ht hx)

theorem cost_slope (cut : Cut L U χ q b) (k : IsCompact L) (cf : ContinuousOn f L)
    (hc : 1 ≤ c) (point : ∀ x ∈ L, f x ^ 2 ≤ c * (‖U x‖ ^ 2 + jetSq U x)) :
    ∃ d : ℝ, 1 ≤ d ∧ ∀ t : ℝ, 0 ≤ t →
      cost L q χ b t f ≤ d * (cost L q χ b t (fun x => ‖U x‖) + slopeEnergy t cut + 1) := by
  refine ⟨max c (cost L q χ b 0 f),hc.trans (le_max_left ..),?_⟩
  intro t ht
  apply (cost_slope_exact cut k cf (zero_le_one.trans hc) point ht).trans
  rw [mul_add (max c _),mul_one]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..)
    (add_nonneg (cost_nonneg ..) (slope_nonneg ..))) (le_max_right ..)

end QSR.DC.Rate
