import QSR.Target
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! Centripetal acceleration at a point where an invariant field follows a
rotation. No derivative of the proportionality factor is assumed. -/
noncomputable section
namespace QSR.Rotation

open QSR.LocalJet Matrix Filter Set
open scoped Topology ContDiff

def K (a o x : V) : V := a ×₃ (x - o)

private def turn (a : V) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap (crossProduct a)

private theorem rotation_hasFDerivAt (a o x : V) : HasFDerivAt (K a o) (turn a) x :=
  (turn a).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const o)

private theorem rotation_derivative (a o x v : V) :
    fderiv ℝ (K a o) x v = a ×₃ v := by
  rw [(rotation_hasFDerivAt a o x).fderiv]
  rfl

theorem acceleration_at_parallel {B : V → V} {a o x : V} {k : ℝ}
    (_hB : DifferentiableAt ℝ B x)
    (hcomm : fderiv ℝ B x (K a o x) - fderiv ℝ (K a o) x (B x) = 0)
    (hparallel : B x = k • K a o x) (ha : a ≠ 0) (hK : K a o x ≠ 0) (hk : k ≠ 0) :
    fderiv ℝ B x (B x) = k^2 • (a ×₃ K a o x) ∧ fderiv ℝ B x (B x) ≠ 0 := by
  have orth : a ⬝ᵥ K a o x = 0 := dot_self_cross _ _
  have nonzero : (a ×₃ K a o x) ≠ 0 := by
    intro hz
    have iden := cross_dot_cross a (K a o x) a (K a o x)
    rw [hz] at iden
    have prod : (a ⬝ᵥ a) * (K a o x ⬝ᵥ K a o x) = 0 := by
      simpa [orth] using iden.symm
    exact (mul_ne_zero (dotProduct_self_eq_zero.not.mpr ha)
      (dotProduct_self_eq_zero.not.mpr hK)) prod
  have eqn : fderiv ℝ B x (B x) = k^2 • (a ×₃ K a o x) := by
    calc
      _ = k • fderiv ℝ B x (K a o x) := by rw [hparallel, map_smul]
      _ = k • (a ×₃ B x) := by rw [sub_eq_zero.mp hcomm, rotation_derivative]
      _ = _ := by rw [hparallel, map_smul, smul_smul, pow_two]
  exact ⟨eqn, eqn ▸ smul_ne_zero (pow_ne_zero 2 hk) nonzero⟩

theorem euler_jet (b : V) (db : Jet) :
    b ᵥ* db = curl db ×₃ b + (1 / 2 : ℝ) • dotGrad b b db db := by
  funext i
  fin_cases i <;>
    simp [curl, dotGrad, Matrix.vecMul, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- The magnetic force balance yields the actual gradient of total pressure. -/
private theorem total_pressure_grad {B : V → V} {p : V → ℝ} {x : V}
    (hB : DifferentiableAt ℝ B x) (hp : DifferentiableAt ℝ p x)
    (hforce : curl (fieldJet B x) ×₃ B x = grad p x) :
    grad (fun y => p y + (B y ⬝ᵥ B y) * (1 / 2)) x = fderiv ℝ B x (B x) := by
  have hsq : DifferentiableAt ℝ (fun y => B y ⬝ᵥ B y) x := by
    unfold dotProduct
    fun_prop
  rw [← eval_fieldJet, euler_jet, hforce, ← grad_dot hB hB]
  funext i
  simp only [grad, fderiv_add hp (hsq.mul_const _), fderiv_mul_const hsq _,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]

theorem total_pressure_noncritical {B : V → V} {p : V → ℝ} {a o x : V} {k : ℝ}
    (hB : DifferentiableAt ℝ B x) (hp : DifferentiableAt ℝ p x)
    (hcomm : fderiv ℝ B x (K a o x) - fderiv ℝ (K a o) x (B x) = 0)
    (hparallel : B x = k • K a o x) (ha : a ≠ 0) (hK : K a o x ≠ 0) (hk : k ≠ 0)
    (hforce : curl (fieldJet B x) ×₃ B x = grad p x) :
    grad (fun y => p y + (B y ⬝ᵥ B y) * (1 / 2)) x ≠ 0 := by
  rw [total_pressure_grad hB hp hforce]
  exact (acceleration_at_parallel hB hcomm hparallel ha hK hk).2

/-- On the plane normal to a nonzero velocity, the equation ω × v = w
has the unique solution (v × w)/(v · v), provided w is normal to v. -/
theorem axis_rotation_reconstruction (v w : V) (hv : v ≠ 0) :
    let h := v ⬝ᵥ v
    let ang := (1 / h) • (v ×₃ w)
    0 < h ∧ ang ⬝ᵥ v = 0 ∧ (v ⬝ᵥ w = 0 → ang ×₃ v = w) ∧
      ∀ old : V, old ⬝ᵥ v = 0 → w = old ×₃ v → ang = old := by
  dsimp only
  have hpos : 0 < v ⬝ᵥ v := by
    exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
      (Ne.symm (show v ⬝ᵥ v ≠ 0 from dotProduct_self_eq_zero.not.mpr hv))
  have triple (s : V) :
      (v ×₃ s) ×₃ v = (v ⬝ᵥ v) • s - (s ⬝ᵥ v) • v ∧
      v ×₃ (s ×₃ v) = (v ⬝ᵥ v) • s - (s ⬝ᵥ v) • v := by
    constructor <;> funext i <;> fin_cases i <;>
      simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
  refine ⟨hpos, ?_, ?_, ?_⟩
  · have hc : (v ×₃ w) ⬝ᵥ v = 0 := (dotProduct_comm _ _).trans (dot_self_cross v w)
    rw [smul_dotProduct, hc, smul_zero]
  · intro horth
    have hw : w ⬝ᵥ v = 0 := (dotProduct_comm _ _).trans horth
    simp [map_smul, (triple w).1, hw, smul_smul, hpos.ne']
  · intro old horth hw
    rw [hw, (triple old).2, horth, zero_smul, sub_zero, smul_smul]
    simp [hpos.ne']

theorem div_cross_jet (b k : V) (db dk : Jet) :
    (crossJet b k db dk).trace = curl db ⬝ᵥ k - curl dk ⬝ᵥ b := by
  simp [crossJet, Matrix.trace, Matrix.diag, Fin.sum_univ_three, cross_apply, curl, dotProduct]
  ring

/-- Divergence of the actual differentiated Q2. -/
theorem flux_laplacian {B U : V → V} {χ : V → ℝ} {x : V}
    (hB : DifferentiableAt ℝ B x) (hU : DifferentiableAt ℝ U x)
    (hQ2 : (fun y => B y ×₃ U y) =ᶠ[𝓝 x] grad χ) :
    (fieldJet (grad χ) x).trace = curl (fieldJet B x) ⬝ᵥ U x - curl (fieldJet U x) ⬝ᵥ B x := by
  have hjet : fieldJet (fun y => B y ×₃ U y) x = fieldJet (grad χ) x := by
    unfold fieldJet
    rw [hQ2.fderiv_eq]
  rw [← hjet, fieldJet_cross hB hU, div_cross_jet]

/-- Differentiating Q2 for a rigid rotation gives the Cartesian Laplacian
of the flux, including the angular-velocity term away from a critical point. -/
theorem rotation_laplacian {B : V → V} {χ : V → ℝ} {a o x : V}
    (hB : DifferentiableAt ℝ B x) (hQ2 : (fun y => B y ×₃ K a o y) =ᶠ[𝓝 x] grad χ) :
    (fieldJet (grad χ) x).trace = curl (fieldJet B x) ⬝ᵥ K a o x - 2 * (a ⬝ᵥ B x) := by
  have hc : curl (fieldJet (K a o) x) = (2 : ℝ) • a := by
    funext i
    fin_cases i <;> simp [curl, fieldJet, rotation_derivative, basisVec, Pi.single_apply, cross_apply]
      <;> ring
  rw [flux_laplacian hB (rotation_hasFDerivAt a o x).differentiableAt hQ2,
    hc, smul_dotProduct, smul_eq_mul]

/-- The height of a periodic axis in any fixed direction has a critical point. -/
theorem axis_height_rolle {γ : ℝ → V} (hγ : QSR.Target.AxisParam γ) (a : V) :
    ∃ s : ℝ, a ⬝ᵥ deriv γ s = 0 := by
  have hper : γ 0 = γ (2 * Real.pi) := (hγ.2.2 _ _).mpr ⟨-1, by simp⟩
  have hheight (s : ℝ) : HasDerivAt ((dotCLM a) ∘ γ) (a ⬝ᵥ deriv γ s) s :=
    (dotCLM a).hasFDerivAt.comp_hasDerivAt s (hγ.1.differentiable (by simp) s).hasDerivAt
  obtain ⟨s, _, hnormal⟩ := exists_hasDerivAt_eq_zero (mul_pos (by norm_num) Real.pi_pos)
    ((dotCLM a).continuous.comp hγ.1.continuous).continuousOn
    (congrArg (dotCLM a) hper) (fun s _ => hheight s)
  exact ⟨s, hnormal⟩

/-- A regular periodic space curve cannot be contained in the line on which
a nontrivial rotation vanishes. Rolle is applied to its height along a. -/
theorem exists_nonfixed_on_axis {γ : ℝ → V} {a o : V} (hγ : QSR.Target.AxisParam γ) (ha : a ≠ 0) :
    ∃ s : ℝ, K a o (γ s) ≠ 0 := by
  by_contra! haxis
  have hreg (s : ℝ) : HasDerivAt γ (deriv γ s) s :=
    (hγ.1.differentiable (by simp) s).hasDerivAt
  obtain ⟨s, hnormal⟩ := axis_height_rolle hγ a
  have hD : HasDerivAt ((K a o) ∘ γ) (a ×₃ deriv γ s) s :=
    (rotation_hasFDerivAt a o (γ s)).comp_hasDerivAt s (hreg s)
  have hz : (K a o) ∘ γ = fun _ => 0 := funext haxis
  have hcross : a ×₃ deriv γ s = 0 := by simpa [hz] using hD.deriv.symm
  have identity := cross_dot_cross a (deriv γ s) a (deriv γ s)
  rw [hcross, hnormal] at identity
  exact (mul_ne_zero (dotProduct_self_eq_zero.not.mpr ha)
    (dotProduct_self_eq_zero.not.mpr (hγ.2.1 s))) (by simpa using identity.symm)

#print axioms rotation_laplacian
#print axioms flux_laplacian
#print axioms axis_height_rolle
#print axioms exists_nonfixed_on_axis
#print axioms acceleration_at_parallel
#print axioms total_pressure_noncritical
#print axioms axis_rotation_reconstruction

end QSR.Rotation
