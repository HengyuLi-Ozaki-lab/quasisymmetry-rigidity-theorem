import Absorb22
import Slope22

/-! The decomposition on the actual physical band, with the weights
and cutoff used by Cut.coupled. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.LocalJet QSR.Target QSR.FrontCarleman QSR.RotationVariation
open QSR.TransverseFlux QSR.GradedFront QSR.Weighted QSR.Source
open MeasureTheory Set Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1100000

variable {Ω W Z : Set V} {B u : Target.Field} {p ψ : Scalar} {a o x w : V}
    {α β s R r l ε : ℝ} {q χ : Smooth}

theorem cost_split {L : Set V} {b : ℝ} {δ₁ S₁ n₁ : Scalar}
    (k : IsCompact L) (Scont : ContinuousOn S₁ L) (ncont : ContinuousOn n₁ L)
    (eq : ∀ x ∈ L, δ₁ x + n₁ x = S₁ x) (t : ℝ) :
    cost L q χ b t δ₁ ≤ 2 * cost L q χ b t S₁ + 2 * cost L q χ b t n₁ := by
  have hd : ContinuousOn δ₁ L := (Scont.sub ncont).congr
    (fun x hx => (eq_sub_of_add_eq (eq x hx)))
  have ready := fun f (hf : ContinuousOn f L) => slope_cost_int k hf q χ b t
  unfold cost Weighted.energy
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add ((ready _ Scont).const_mul 2) ((ready _ ncont).const_mul 2)]
  refine setIntegral_mono_on (ready _ hd) (((ready _ Scont).const_mul _).add
    ((ready _ ncont).const_mul _)) k.measurableSet ?_
  intro x hx
  have e : δ₁ x ^ 2 ≤ 2*S₁ x ^ 2 + 2*n₁ x ^ 2 := by
    rw [← eq x hx]
    nlinarith only [sq_nonneg (δ₁ x + 2*n₁ x)]
  have z := mul_le_mul_of_nonneg_left e
    (mul_nonneg (Real.exp_pos (t*tag q b x)).le (sq_nonneg (χ.value x)))
  simp only [Weighted.density]
  linarith only [z]

theorem split_input (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (fb : FrontBand Ω B u (signedNormal ψ w α) p ψ a o w α β s R)
    (prep : PreparedPair Ω W Z B u p ψ a o w l r ε q χ) (hR : r < R) (t : ℝ) :
    cost (band Ω ψ w r) q χ (baseline l r) t (δ ψ a o) ≤
      2 * cost (band Ω ψ w r) q χ (baseline l r) t (S B p ψ a o) +
      2 * cost (band Ω ψ w r) q χ (baseline l r) t (n B u p ψ a o) :=
  cost_split prep.compact
    (fun _ hx => (S_smooth ho he hq (prep.within hx) (prep.regular _ hx)
      (fb.j_ne hR hx) a o).continuousAt.continuousWithinAt)
    (fun _ hx => (n_smooth he hq (prep.within hx) (prep.regular _ hx)
      (fb.j_ne hR hx) a o).continuousAt.continuousWithinAt)
    (fun _ hx => delta_n ho he hq (prep.within hx) (prep.regular _ hx) (fb.j_ne hR hx) a o) t

end QSR.DC.Rate
