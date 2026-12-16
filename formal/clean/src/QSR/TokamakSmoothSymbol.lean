import QSR.AxisClosureMoment
import QSR.TokamakSmoothElimination

/-! Uniform ellipticity of the scalar outer factor in the smooth circular-axis
system. All metric lengths and principal symbols use the Euclidean dot product. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.CircleElimination QSR.FluxTransport QSR.RotationVariation Matrix Set Filter
open scoped ContDiff Topology

def tokamakEllipticSymbol (B : Field) (p α : Scalar) (x ξ : V) : ℝ :=
  ξ ⬝ᵥ ξ + (2 * α x / strength B x) * (grad (totalPressure p B) x ⬝ᵥ ξ) * (B x ⬝ᵥ ξ)

private theorem abs_dot_bound (u v : V) : |u ⬝ᵥ v| ≤ cartLength u * cartLength v := by
  have one (b : V) : b ⬝ᵥ v ≤ cartLength b * cartLength v := by
    simpa [cartLength,dotProduct,pow_two] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ b v
  have neg := one (-u)
  rw [neg_dotProduct,show cartLength (-u) = cartLength u by simp [cartLength]] at neg
  exact abs_le.mpr ⟨by linarith,one u⟩

private theorem length_cont : Continuous cartLength :=
  Real.continuous_sqrt.comp ((dotCLM.continuous.comp continuous_id).clm_apply continuous_id)

/-- A continuous coefficient vanishing at the axis gives the two-sided
one-half / three-halves principal bound on one neighborhood, for every covector. -/
theorem tokamak_symbol_elliptic_near {Ω : Set V} {B : Field} {p α : Scalar} {x : V}
    (he : Equilibrium Ω B p) (hx : x ∈ Ω) (hα : ContinuousAt α x) (zero : α x = 0) :
    (∀ ξ : V, tokamakEllipticSymbol B p α x ξ = ξ ⬝ᵥ ξ) ∧
    ∀ᶠ y in 𝓝 x, ∀ ξ : V, (ξ ⬝ᵥ ξ)/2 ≤ tokamakEllipticSymbol B p α y ξ ∧
      tokamakEllipticSymbol B p α y ξ ≤ 3*(ξ ⬝ᵥ ξ)/2 := by
  refine ⟨fun ξ => by simp [tokamakEllipticSymbol,zero],?_⟩
  let R := grad (totalPressure p B)
  let c := fun y => 2 * α y / strength B y
  have hb := smoothAt_of_near he.smoothB (subset_closure hx)
  have hp := smoothAt_of_near he.smoothP (subset_closure hx)
  have hh : ContDiffAt ℝ ∞ (strength B) x := (dotCLM.contDiff.contDiffAt.comp x hb).clm_apply hb
  have ht : ContDiffAt ℝ ∞ (totalPressure p B) x := (contDiffAt_const.mul hp).add hh
  have hr : ContinuousAt R x :=
    coordGradient.continuous.continuousAt.comp (ht.fderiv_right (m := ∞) (by simp)).continuousAt
  have hn : strength B x ≠ 0 := dotProduct_self_eq_zero.not.mpr (he.nonzero x (subset_closure hx))
  have hc : ContinuousAt c x := (continuousAt_const.mul hα).div hh.continuousAt hn
  have bound : ∀ᶠ y in 𝓝 x, |c y| * cartLength (R y) * cartLength (B y) < 1/2 := by
    apply ((hc.abs.mul (length_cont.continuousAt.comp hr)).mul
      (length_cont.continuousAt.comp hb.continuousAt)).eventually_lt continuousAt_const
    simp [c,zero]
  filter_upwards [bound] with y hy ξ
  let e := ξ ⬝ᵥ ξ
  have pos : 0 ≤ e := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have sq : cartLength ξ ^ 2 = e := Real.sq_sqrt pos
  have perturb : |c y * (R y ⬝ᵥ ξ) * (B y ⬝ᵥ ξ)| ≤ e/2 := calc
    _ = |c y| * |R y ⬝ᵥ ξ| * |B y ⬝ᵥ ξ| := by rw [abs_mul,abs_mul]
    _ ≤ |c y| * (cartLength (R y) * cartLength ξ) * (cartLength (B y) * cartLength ξ) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_dot_bound _ _) (abs_nonneg _))
        (abs_dot_bound _ _) (abs_nonneg _) (by unfold cartLength; positivity)
    _ = (|c y| * cartLength (R y) * cartLength (B y)) * e := by rw [← sq]; ring
    _ ≤ e/2 := by linarith [mul_le_mul_of_nonneg_right hy.le pos]
  obtain ⟨lo,hi⟩ := abs_le.mp perturb
  change e/2 ≤ e + c y * (R y ⬝ᵥ ξ) * (B y ⬝ᵥ ξ) ∧
    e + c y * (R y ⬝ᵥ ξ) * (B y ⬝ᵥ ξ) ≤ 3*e/2
  constructor <;> linarith

/-- The ellipticity estimate uses the pressure profile constructed from the
physical fields and its actual coefficient alpha, the same around every axis point. -/
theorem strongQS_axis_elliptic_profile {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ (H : ℝ) (P : Plane → ℝ), 0 < H ∧ ∀ x ∈ closure Ω, grad ψ x = 0 →
      let α := tokamakEliminationAlpha B H P
      (∀ ξ : V, tokamakEllipticSymbol B p α x ξ = ξ ⬝ᵥ ξ) ∧
      ∀ᶠ y in 𝓝 x, y ∈ Ω ∧ p y = P (tokamakMagneticObservations B H y) ∧
        0 < tokamakPhysicalDenominator B H P y ∧
        ∀ ξ : V, (ξ ⬝ᵥ ξ)/2 ≤ tokamakEllipticSymbol B p α y ξ ∧
          tokamakEllipticSymbol B p α y ξ ≤ 3*(ξ ⬝ᵥ ξ)/2 := by
  obtain ⟨H,_,P,_,hp,_,_,_,axis⟩ := strongQS_axis_smooth_elimination ho he hq
  refine ⟨H,P,hp,?_⟩
  intro x hx critical
  obtain ⟨_,zero,germ⟩ := axis x hx critical
  have atx := germ.self_of_nhds
  obtain ⟨normed,near⟩ := tokamak_symbol_elliptic_near he atx.1 atx.2.2.2.2.1.continuousAt zero
  exact ⟨normed,(germ.and near).mono fun _ h => ⟨h.1.1,h.1.2.2.1,h.1.2.1,h.2⟩⟩

#print axioms strongQS_axis_elliptic_profile
#print axioms tokamak_symbol_elliptic_near
end QSR.Target
