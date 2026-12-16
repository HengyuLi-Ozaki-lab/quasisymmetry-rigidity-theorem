import QSR.ControlWitnessFields
import QSR.ControlWitnessBoundary
import QSR.TokamakCircleTheorem
import QSR.TokamakSmoothCircleTheorem

/-! Non-vacuity and two direct applications to one explicit Cartesian input. -/
noncomputable section
namespace QSR.ControlWitness
open QSR.LocalJet QSR.Target QSR.Rotation QSR.RotationVariation Matrix Set
open scoped Topology ContDiff

theorem equilibrium : Equilibrium omega B p := by
  obtain ⟨sb,sp,_,_⟩ := witness_fields_smooth
  refine ⟨sb,sp,fun x hx => (witness_field_identities x (subset_closure hx)).1,
    fun x hx => (witness_field_identities x (subset_closure hx)).2.1,?_,
    fun x hx => (witness_field_identities x hx).2.2.1⟩
  intro x hx ρ defn
  apply witness_tangent hx _ ρ defn
  rw [←eval_grad]
  exact (witness_field_identities x (frontier_subset_closure hx)).2.2.2.1

theorem strong_qs : StrongQS omega B p psi u := by
  obtain ⟨_,_,sψ,su⟩ := witness_fields_smooth
  have flux : Flux omega B p psi := by
    refine ⟨sψ,fun x hx => (witness_field_identities x (subset_closure hx)).2.2.2.1,
      ⟨1/16,fun x hx => ?_⟩,⟨gamma,gamma_param,gamma_inside,fun _ hx => critical_on_closure hx,witness_normal⟩,
      ⟨fun r => -2*r, fun _ _ => rfl⟩⟩
    simpa only [omega_frontier, mem_setOf_eq] using hx
  refine ⟨flux,su,⟨gamma 0,subset_closure (gamma_inside (mem_range_self _)),?_⟩,
    fun x hx => (witness_field_identities x (subset_closure hx)).2.2.2.2.1,
    fun x hx => (witness_field_identities x (subset_closure hx)).2.2.2.2.2.1,
    fun x hx => (witness_field_identities x (subset_closure hx)).2.2.2.2.2.2⟩
  intro e
  have h := congrFun e 1
  simp [u,gamma] at h

theorem axis_normal_nonzero : axisNormal≠0 := by
  intro e
  have h := congrFun e 2
  simp [axisNormal] at h

/-- The same data meet the full hypotheses of both headline theorems. -/
theorem joint_witness :
    Domain omega ∧ Equilibrium omega B p ∧ StrongQS omega B p psi u ∧ axisNormal≠0 ∧
    (0:ℝ)<1 ∧ (∀ y : V, (y∈closure omega ∧ grad psi y=0) ↔
      axisNormal ⬝ᵥ (y-0)=0 ∧ (y-0) ⬝ᵥ (y-0)=1) ∧ AnalyticOnNhd ℝ B omega :=
  ⟨witness_domain,equilibrium,strong_qs,axis_normal_nonzero,zero_lt_one,witness_circle,witness_analytic_B⟩

/-- Apply both general theorems. The flux, magnetic field, rotation and domain
are the very same closed-form data in both branches. -/
theorem instantiate_T0_T1 :
    (∃ c : ℝ, c≠0 ∧ (∀ y∈closure omega, K axisNormal 0 y=c • u y) ∧
      StrongQS omega B p (fun y => c*psi y) (K axisNormal 0) ∧ Killing omega (K axisNormal 0)) ∧
    (∃ ε : ℝ, 0<ε ∧ ∀ x∈closure omega, grad psi x=0 → ∀ y : V,
      (y-x) ⬝ᵥ (y-x)≤ε^2 → y∈omega ∧ variation (K axisNormal 0) B y=0) := by
  obtain ⟨dom,equ,qs,axisN,rp,circ,analytic⟩ := joint_witness
  exact ⟨analytic_strongQS_circle_killing_output dom equ qs axisN rp circ analytic,
    strongQS_smooth_circular_axis_tube dom equ qs axisN rp circ⟩

#print axioms equilibrium
#print axioms strong_qs
#print axioms joint_witness
#print axioms instantiate_T0_T1
end QSR.ControlWitness
