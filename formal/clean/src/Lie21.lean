import LieBase21

/-! Lie derivative of the angular covector along the symmetry generator.
The three frame pairings are constant on the open regular set. Only B and
u commute with u, so the transverse commutator must be retained. -/
noncomputable section
namespace QSR.DC
open QSR.LocalJet QSR.Target QSR.Rotation QSR.RotationVariation
open QSR.TokamakMeridionalObstruction QSR.FrontCramer.Turn
open Set Filter Matrix
open scoped Topology ContDiff
open private grad_smooth from QSR.RankNecessity

variable {Ω : Set V} {B u X : Target.Field} {p ψ : Scalar} {x : V}
variable {A : V → V →L[ℝ] ℝ}

def covLie (u : Target.Field) (A : V → V →L[ℝ] ℝ) (x : V) : V →L[ℝ] ℝ :=
  fderiv ℝ A x (u x) + (A x).comp (fderiv ℝ u x)

theorem covLie_apply (u : Target.Field) (dA : DifferentiableAt ℝ A x)
    (dX : DifferentiableAt ℝ X x) :
    covLie u A x (X x) = act u (fun y => A y (X y)) x + A x (QSR.RotationVariation.variation X u x) := by
  rw [act,fderiv_clm_apply dA dX,QSR.RotationVariation.variation,map_sub]
  change fderiv ℝ A x (u x) (X x) + A x (fderiv ℝ u x (X x)) =
    A x (fderiv ℝ X x (u x)) + fderiv ℝ A x (u x) (X x) + _
  ring

theorem covLie_const (u : Target.Field) (dA : DifferentiableAt ℝ A x)
    (dX : DifferentiableAt ℝ X x) {c : ℝ} (eq : ∀ᶠ y in 𝓝 x, A y (X y) = c) :
    covLie u A x (X x) = - A x (QSR.RotationVariation.variation u X x) := by
  have e : (fun y => A y (X y)) =ᶠ[𝓝 x] fun _ => c := eq
  rw [covLie_apply u dA dX,act,e.fderiv_eq,fderiv_const,Pi.zero_apply,ContinuousLinearMap.zero_apply,
    zero_add,QSR.RotationVariation.variation,QSR.RotationVariation.variation,← map_neg,neg_sub]

theorem covLie_dualB (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p ψ u) (ix : x ∈ Ω) (reg : grad ψ x ≠ 0) :
    covLie u (dualB u ψ) x =
      -(dualB u ψ x (QSR.RotationVariation.variation u (fluxNormal ψ) x)) • fderiv ℝ ψ x := by
  have regNear : ∀ᶠ y in 𝓝 x, grad ψ y ≠ 0 :=
    (grad_smooth (smoothAt_of_near hq.flux.smoothFlux (subset_closure ix))).continuousAt.eventually_ne reg
  have dA := (dualB_smooth hq ix reg).differentiableAt (by simp)
  have dn := (frame_smooth he hq ix reg).2.differentiableAt (by simp)
  have db := (smoothAt_of_near he.smoothB (subset_closure ix)).differentiableAt (by simp)
  have du := (smoothAt_of_near hq.smoothU (subset_closure ix)).differentiableAt (by simp)
  have n : fderiv ℝ ψ x (fluxNormal ψ x) = 1 := QSR.GradedFront.first_normal_flux reg
  have unit : signedD ψ 1 x (fluxNormal ψ x) = 1 := by simpa [signedD] using n
  apply transverse_ext hq ix unit
  · have c : ∀ᶠ y in 𝓝 x, dualB u ψ y (fluxNormal ψ y) = 0 := by
      filter_upwards [ho.isOpen.mem_nhds ix,regNear] with y iy ry using (dualB_data hq iy ry).1
    rw [covLie_const u dA dn c,ContinuousLinearMap.smul_apply,smul_eq_mul,n,mul_one]
  · have c : ∀ᶠ y in 𝓝 x, dualB u ψ y (B y) = 1 := by
      filter_upwards [ho.isOpen.mem_nhds ix,regNear] with y iy ry using (dualB_data hq iy ry).2.1
    have com : QSR.RotationVariation.variation u B x = 0 := (interior_identities ho he hq ix).2.1
    rw [covLie_const u dA db c,com,map_zero,neg_zero,ContinuousLinearMap.smul_apply,smul_eq_mul,
      ← eval_grad,hq.flux.fieldTangent x ix,mul_zero]
  · have c : ∀ᶠ y in 𝓝 x, dualB u ψ y (u y) = 0 := by
      filter_upwards [ho.isOpen.mem_nhds ix,regNear] with y iy ry using (dualB_data hq iy ry).2.2
    have com : QSR.RotationVariation.variation u u x = 0 := sub_self _
    rw [covLie_const u dA du c,com,map_zero,neg_zero,ContinuousLinearMap.smul_apply,smul_eq_mul,
      (interior_identities ho he hq ix).1,mul_zero]

theorem lie_dualB (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p ψ u) (ix : x ∈ Ω) (reg : grad ψ x ≠ 0) (a o : V) :
    dualB u ψ x (QSR.RotationVariation.variation (K a o) u x) =
    -act u (fun y => dualB u ψ y (K a o y)) x -
      dualB u ψ x (QSR.RotationVariation.variation u (fluxNormal ψ) x) * act (K a o) ψ x := by
  have dK : DifferentiableAt ℝ (K a o) x :=
    (crossCLM a).differentiableAt.comp x (differentiableAt_id.sub_const o)
  have t := covLie_apply u ((dualB_smooth hq ix reg).differentiableAt (by simp)) dK
  rw [covLie_dualB ho he hq ix reg,ContinuousLinearMap.smul_apply,smul_eq_mul] at t
  unfold act at *
  linear_combination -t

end QSR.DC
