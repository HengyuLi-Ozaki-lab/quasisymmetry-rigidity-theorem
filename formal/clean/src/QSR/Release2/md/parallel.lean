import QSR.Release2.mb.orbit_physical_hits
import QSR.Release2.ma.nondegenerate_input
import QSR.AxisIntrinsic
import QSR.LinearPropagation

/-! Collinearity of the same rotation and the original strong-QS generator on
all regular interior points under the physical surface condition (N). -/
noncomputable section
set_option autoImplicit false
namespace QSR.Target
open QSR.LocalJet QSR.FluxTransport QSR.Rotation QSR.RotationVariation
open QSR.MagneticOrbit QSR.LinearPropagation Matrix Set Filter
open private rot_deriv from QSR.RotationVariation
open scoped Topology ContDiff

/-- At a marked point the two common tangent observations have nonzero rank.
The scalar denominator is the measured physical pairing B·u. -/
theorem strongQS_rotation_parallel_at_mark {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (a o : V) {x : V} (inside : x∈Ω) (mark : (B x ⬝ᵥ u x)*alongB B x ≠ 0)
    (comm : variation (K a o) B x=0) (tangent : act (K a o) ψ x=0) :
    K a o x = ((K a o x ⬝ᵥ B x)/(u x ⬝ᵥ B x)) • u x := by
  obtain ⟨up,_,uh,_⟩ := interior_identities ho he hq inside
  change fderiv ℝ (strength B) x (u x)=0 at uh
  have hb := (smoothAt_of_near he.smoothB (subset_closure inside)).differentiableAt (by simp)
  have hk : fderiv ℝ (strength B) x (K a o x)=0 := by
    change fderiv ℝ (fun y => B y ⬝ᵥ B y) x (K a o x)=0
    rw [eval_strength hb, eval_fieldJet, sub_eq_zero.mp comm, (rot_deriv a o x).fderiv]
    change 2*(B x ⬝ᵥ (a ×₃ B x))=0
    rw [dot_cross_self,mul_zero]
  let n := grad ψ x ×₃ grad (strength B) x
  have rank : B x ⬝ᵥ n≠0 := by
    change B x ⬝ᵥ (grad ψ x ×₃ grad (strength B) x)≠0
    rw [triple_product_permutation,←hq.crossEq x inside,cross_dot_cross,
      eval_grad,eval_grad,uh,mul_zero,sub_zero,dotProduct_comm (u x) (B x)]
    exact mul_ne_zero (right_ne_zero_of_mul mark) (left_ne_zero_of_mul mark)
  have ru : (B x ⬝ᵥ n) • u x = (u x ⬝ᵥ B x) • n :=
    common_normal ((eval_grad ..).trans up) ((eval_grad ..).trans uh)
  have rk : (B x ⬝ᵥ n) • K a o x = (K a o x ⬝ᵥ B x) • n :=
    common_normal ((eval_grad ..).trans tangent) ((eval_grad ..).trans hk)
  have nz : u x ⬝ᵥ B x≠0 := by rw [dotProduct_comm]; exact left_ne_zero_of_mul mark
  apply (smul_right_injective _ rank)
  change (B x ⬝ᵥ n) • K a o x = (B x ⬝ᵥ n) • (((K a o x ⬝ᵥ B x)/(u x ⬝ᵥ B x)) • u x)
  rw [smul_comm (B x ⬝ᵥ n) ((K a o x ⬝ᵥ B x)/_),ru,rk,smul_smul,div_mul_cancel₀ _ nz]

/-- One numerical proportionality factor propagates for both signs of time
along the entire physical magnetic line. -/
theorem strongQS_rotation_parallel_along_field {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (a o : V) {γ : ℝ → V} (inside : ∀ t, γ t∈Ω) (ode : ∀ t, HasDerivAt γ (B (γ t)) t)
    (comm : ∀ t, variation (K a o) B (γ t)=0) {s t c : ℝ}
    (base : K a o (γ s)=c • u (γ s)) : K a o (γ t)=c • u (γ t) := by
  let A := fun r : ℝ => fderiv ℝ B (γ r)
  let h := fun r : ℝ => K a o (γ r)-c • u (γ r)
  have cA : Continuous A := continuous_iff_continuousAt.mpr fun r =>
    ((smoothAt_of_near he.smoothB (subset_closure (inside r))).fderiv_right (m:=∞) (by simp)).continuousAt.comp
      (f:=γ) (ode r).continuousAt
  have dh (r : ℝ) : HasDerivAt h (A r (h r)) r := by
    have dk := (rot_deriv a o (γ r)).comp_hasDerivAt r (ode r)
    have du := ((smoothAt_of_near hq.smoothU (subset_closure (inside r))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r (ode r)
    have k := sub_eq_zero.mp (comm r)
    have ueq := sub_eq_zero.mp (interior_identities ho he hq (inside r)).2.1
    simpa only [h,A,map_sub,map_smul,k,ueq,(rot_deriv a o (γ r)).fderiv] using dk.sub (du.const_smul c)
  exact sub_eq_zero.mp (zero_of_linear_ode A h cA dh (s:=s) (t:=t) (sub_eq_zero.mpr base))

/-- Under (N), the closed-domain symmetry defects force the same geometric
rotation to be collinear with the original generator at every regular interior
point. The coefficient is not presupposed to have a sign or to be nonzero. -/
theorem strongQS_regular_rotation_parallel {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (nondeg : NondegenerateFluxSurfaces Ω B u ψ) (a o : V)
    (symmetry : ∀ y∈closure Ω, variation (K a o) B y=0 ∧ act (K a o) ψ y=0) :
    ∀ x∈Ω, grad ψ x≠0 → ∃ c : ℝ, K a o x=c • u x := by
  intro x inside regular
  obtain ⟨y,m,eqn,c,g⟩ := nondeg x inside regular
  obtain ⟨t,γ,mark,atTime,stays,ode⟩ := strongQS_every_physical_magnetic_orbit_hits ho he hq inside regular
    ⟨y,m,eqn,mul_ne_zero c g⟩ (subset_closure inside) rfl
  have sy (s : ℝ) := symmetry (γ s) (subset_closure (stays s).1)
  have seed := strongQS_rotation_parallel_at_mark ho he hq a o (stays 0).1 mark (sy 0).1 (sy 0).2
  refine ⟨(K a o (γ 0) ⬝ᵥ B (γ 0))/(u (γ 0) ⬝ᵥ B (γ 0)),?_⟩
  exact atTime ▸ strongQS_rotation_parallel_along_field ho he hq a o (fun s => (stays s).1) ode (fun s => (sy s).1) (t:=t) seed

#print axioms strongQS_rotation_parallel_at_mark
#print axioms strongQS_rotation_parallel_along_field
#print axioms strongQS_regular_rotation_parallel
end QSR.Target
