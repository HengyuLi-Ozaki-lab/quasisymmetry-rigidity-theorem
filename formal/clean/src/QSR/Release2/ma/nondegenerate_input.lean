import QSR.ControlWitness
import QSR.TokamakRegularInterface

/-! Review 3 condition (N) in terms of the input fields, and its concrete
realization at a marked point on every regular leaf of the Solov'ev control. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.FluxTransport QSR.RotationVariation Matrix Set
open scoped Topology ContDiff

def NondegenerateFluxSurfaces (Ω : Set V) (B u : Field) (ψ : Scalar) : Prop :=
  ∀ x∈Ω, grad ψ x≠0 → ∃ y∈closure Ω, ψ y=ψ x ∧ B y ⬝ᵥ u y≠0 ∧ act B (strength B) y≠0

theorem field_total_pressure_action {Ω : Set V} {B : Field} {p : Scalar} (he : Equilibrium Ω B p)
    {x : V} (hx : x∈Ω) : act B (totalPressure p B) x=act B (strength B) x := by
  have sb := smoothAt_of_near he.smoothB (subset_closure hx)
  have sp := smoothAt_of_near he.smoothP (subset_closure hx)
  have sh : ContDiffAt ℝ ∞ (strength B) x := (dotCLM.contDiff.contDiffAt.comp x sb).clm_apply sb
  have d := DFunLike.congr_fun (((sp.differentiableAt (by simp)).hasFDerivAt.const_mul 2).add
    (sh.differentiableAt (by simp)).hasFDerivAt).fderiv (B x)
  have dp : fderiv ℝ p x (B x)=0 := by
    rw [←eval_grad,←he.force x hx,dot_cross_self]
  change fderiv ℝ (fun y => 2*p y+strength B y) x (B x)=_
  rw [d]; simp [dp,act]
end QSR.Target

namespace QSR.ControlWitness
open QSR.Target QSR.LocalJet QSR.FluxTransport QSR.RotationVariation Set Matrix Filter
open scoped Topology ContDiff
open private patch patch_contains dot_uB patch_open D_eval D q_D dq line from QSR.ControlWitnessFields

private theorem strength_eq {y : V} (hy : y∈patch) : strength B y=(q y)^2-3*q y+3 := by
  have F := Real.sq_sqrt hy.2.le
  change (toroidal y)^2=1-4*psi y at F
  unfold strength B
  simp only [dotProduct,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  have nz := hy.1.ne'
  field_simp [nz]
  dsimp only [q,psi] at F ⊢
  linear_combination ((y 0)^2+(y 1)^2)*F

theorem witness_condition_N : NondegenerateFluxSurfaces omega B u psi := by
  intro x hx reg
  have ppos : 0<psi x := by
    change 0<((q x-1)/2)^2+(x 2)^2
    by_contra! h
    apply reg
    have a : q x-1=0 := by nlinarith only [h,sq_nonneg (x 2),sq_nonneg (q x-1)]
    have b : x 2=0 := by nlinarith only [h,sq_nonneg (q x-1),sq_nonneg (x 2)]
    rw [grad_psi,a,b]; simp
  let z := Real.sqrt (psi x)
  let y : V := ![1,0,z]
  have hq : q y=1 := by norm_num [y,q]
  have zz : z^2=psi x := Real.sq_sqrt ppos.le
  have ly : psi y=psi x := by simpa [psi,hq,y,z,q] using zz
  have inside : y∈omega := by change psi y<_; rw [ly]; exact hx
  have patchY := patch_contains (subset_closure inside)
  refine ⟨y,subset_closure inside,ly,?_,?_⟩
  · rw [dotProduct_comm,dot_uB patchY]
    exact (Real.sqrt_pos.mpr patchY.2).ne'
  · have eq : strength B =ᶠ[𝓝 y] fun w => (q w)^2-3*q w+3 :=
      (show ∀ᶠ w in 𝓝 y, w∈patch from patch_open.mem_nhds patchY).mono fun w hw => strength_eq hw
    have poly : Differentiable ℝ (fun w => (q w)^2-3*q w+3) := by unfold q; fun_prop
    have h := q_D y (B y)
    have deriv := (((h.pow 2).sub (h.const_mul 3)).add_const 3)
    have jet := D_eval (poly y) deriv
    change fderiv ℝ (strength B) y (B y)≠0
    rw [eq.fderiv_eq (𝕜:=ℝ),jet]
    have gz : 0<z := Real.sqrt_pos.mpr ppos
    simp [dq,B,line,y,q]
    linarith only [gz]
#print axioms witness_condition_N
end QSR.ControlWitness
#print axioms QSR.Target.field_total_pressure_action
