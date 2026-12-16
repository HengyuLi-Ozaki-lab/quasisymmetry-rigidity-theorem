import QSR.Release2.front_coordinates.chart_linear
import QSR.Release2.front_coordinates.compact_elliptic
import QSR.Release2.front_coordinates.cartesian_rows_estimates

/-! Actual three-coordinate jets and their comparison with Cartesian first derivatives. -/
noncomputable section
namespace QSR.FrontResidual
open QSR.Target QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport
open QSR.FrontCoordinates QSR.FrontPeriodic QSR.FrontInvariant QSR.ProjectedTransport
open QSR.CircleElimination QSR.TokamakTaylor QSR.FrontGreen T1SecondOrderNorms
open Matrix Set Filter Function Metric
open scoped Topology ContDiff Interval

def spatial (g : Scalar) (x : V) := coordinateSquare 1 g x
def cube (L : QSR.TokamakTaylor.Cyl→L[ℝ] ℝ) := (L (1,0,0))^2+(L (0,1,0))^2+(L (0,0,1))^2

theorem spatial_sum (g : Scalar) (x : V) : spatial g x=∑ i,(grad g x i)^2 := by
  change grad g x ⬝ᵥ grad g x=_
  simp [dotProduct,pow_two]

theorem spatial_nonneg (g : Scalar) (x : V) : 0≤spatial g x := by
  rw [spatial_sum]; positivity

private theorem scalar_norm_bounds (g : Scalar) (x : V) :
    spatial g x≤3*‖fderiv ℝ g x‖^2 ∧ ‖fderiv ℝ g x‖^2≤3*spatial g x := by
  let L := fderiv ℝ g x
  let c := grad g x
  have v (i : Fin 3) : |c i|≤‖L‖ := by
    have e := L.le_opNorm (basisVec i)
    simpa [c,L,grad,basisVec,Pi.norm_single,Real.norm_eq_abs] using e
  have hL : ‖L‖≤∑ i,|c i| := by
    apply L.opNorm_le_bound (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    intro v
    change ‖fderiv ℝ g x v‖≤_
    rw [←eval_grad,Real.norm_eq_abs,Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [abs_mul,mul_comm (|v i|)]
      exact mul_le_mul_of_nonneg_left (show |v i|≤‖v‖ from norm_le_pi_norm v i) (abs_nonneg _))
  rw [spatial_sum]
  constructor
  · have one (i : Fin 3) : (c i)^2≤‖L‖^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (v i) 2
    simpa [c,L] using (Finset.sum_le_sum (s:=Finset.univ) fun i _ => one i)
  · have e := (pow_le_pow_left₀ (norm_nonneg _) hL 2).trans
      (sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i : Fin 3 => |c i|))
    simpa [c,L,sq_abs] using e

private theorem cube_norm_bounds (L : QSR.TokamakTaylor.Cyl→L[ℝ] ℝ) :
    cube L≤3*‖L‖^2 ∧ ‖L‖^2≤3*cube L := by
  have bound (v : QSR.TokamakTaylor.Cyl) (nv : ‖v‖=1) : (L v)^2≤‖L‖^2 := by
    have e := L.le_opNorm v
    rw [nv,mul_one,Real.norm_eq_abs] at e
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) e 2
  have norm₀ : ‖((1,0,0):QSR.TokamakTaylor.Cyl)‖=1 := by simp [Prod.norm_def]
  have norm₁ : ‖((0,1,0):QSR.TokamakTaylor.Cyl)‖=1 := by simp [Prod.norm_def]
  have norm₂ : ‖((0,0,1):QSR.TokamakTaylor.Cyl)‖=1 := by simp [Prod.norm_def]
  refine ⟨by dsimp only [cube]; linarith [bound _ norm₀,bound _ norm₁,bound _ norm₂],?_⟩
  let vals : Fin 3→ℝ := ![L (1,0,0),L (0,1,0),L (0,0,1)]
  have e := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i : Fin 3 => |vals i|)
  simpa [Fin.sum_univ_three,vals,cube,sq_abs] using (pow_le_pow_left₀ (norm_nonneg _) (ActualChart.three_column_bound L) 2).trans (by
    simpa [Fin.sum_univ_three,vals,cube,sq_abs] using e)

theorem local_square_jets {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ} {r : ℝ}
    {H : ℝ→ℝ} {F : QSR.TokamakTaylor.Cyl→V} (ch : ActualChart Ω B u p ψ y J r H F)
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {b : ℝ} (br : b<r) :
    ∃ C≥1, ∀ q∈Icc (0:ℝ) 1 ×ˢ closedBall (0:Plane) b, ∀ g : Scalar,
    let E := periodicPosition F H
    DifferentiableAt ℝ g (E q) →
      cube (fderiv ℝ (g ∘ E) q)≤C*spatial g (E q) ∧
      spatial g (E q)≤C*cube (fderiv ℝ (g ∘ E) q) := by
  obtain ⟨M,mp,gradBound⟩ := ch.local_first_jet dom eq qs br
  refine ⟨9*M^2,by nlinarith [sq_nonneg (M-1)],?_⟩
  intro q hq g E diff
  obtain ⟨forward,inv⟩ := gradBound q hq g diff
  have plane := cube_norm_bounds (fderiv ℝ (g ∘ E) q)
  have cart := scalar_norm_bounds g (E q)
  have hd : 0≤M^2 := sq_nonneg _
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) forward 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) inv 2
  rw [mul_pow] at h₁ h₂
  exact ⟨by nlinarith only [plane.1,h₁,mul_le_mul_of_nonneg_left cart.2 hd],
    by nlinarith only [cart.1,h₂,mul_le_mul_of_nonneg_left plane.2 hd]⟩

#print axioms local_square_jets
end QSR.FrontResidual
