import QSR.AxisJerkCircle
import QSR.AxisFieldRiccati

/-! Two scalar observations of the original magnetic two-jet characterize roundness. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.FluxTransport QSR.VacuumRank Matrix Set
open scoped ContDiff Topology

/-- Signed torsion read from the field, with the convention used in the Frenet and Riccati laws. -/
def magneticAxisTorsion (B : Field) (x : V) : ℝ :=
  let g := grad (strength B) x
  ((B x ×₃ g) ⬝ᵥ fderiv ℝ (grad (strength B)) x (B x)) / (strength B x * (g ⬝ᵥ g))

/-- Exact squared length of the axis jerk in its two orthogonal normal directions.
The curvature term uses the magnetic derivative of the squared material acceleration. -/
theorem strongQS_axis_jerk_square {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {x : V} (hx : x ∈ closure Ω) (hz : grad ψ x = 0) :
    let h := strength B x
    let n := strength (material B B) x
    let Vn := fderiv ℝ (strength (material B B)) x (B x)
    4*n*strength (axisJerk B) x =
      h^2*Vn^2 + 4*h^3*n^2*(magneticAxisTorsion B x)^2 := by
  obtain ⟨γ,curve,hin,crit,hd⟩ := hq.flux.axis
  obtain ⟨s,rfl⟩ := (crit x hx).mp hz
  let A := material B B
  let g := grad (strength B)
  have mem t := subset_closure (hin (mem_range_self t))
  have zero t := (crit _ (mem t)).mpr (mem_range_self t)
  have tangent := flux_axis_tangency ho he hq.flux curve hin zero hd
  have bsm t := smoothAt_of_near he.smoothB (mem t)
  have bn t := he.nonzero _ (mem t)
  have bdf t := (bsm t).differentiableAt (by simp)
  have adf (t : ℝ) : DifferentiableAt ℝ A (γ t) :=
    (((bsm t).fderiv_right (m := ∞) (by simp)).clm_apply (bsm t)).differentiableAt (by simp)
  have gdf (t : ℝ) : DifferentiableAt ℝ g (γ t) := by
    have sm : ContDiffAt ℝ ∞ (strength B) (γ t) :=
      (dotCLM.contDiff.contDiffAt.comp _ (bsm t)).clm_apply (bsm t)
    exact coordGradient.differentiableAt.comp _
      ((sm.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
  have ba t := axis_acceleration_normal_nonzero ho he hq curve hin zero hd t
  have orth (t : ℝ) : B (γ t) ⬝ᵥ A (γ t) = 0 := (ba t).1
  have ag (t : ℝ) : A (γ t) = (1/2 : ℝ) • g (γ t) :=
    axis_acceleration ho he hq.flux (hin (mem_range_self t)) (zero t)
  let b := B (γ s)
  let v := A (γ s)
  let j := material B A (γ s)
  let h := b ⬝ᵥ b
  let n := v ⬝ᵥ v
  let d := fderiv ℝ (strength A) (γ s) b
  let N := b ×₃ v
  let W := axisJerk B (γ s)
  have hn : h ≠ 0 := dotProduct_self_eq_zero.not.mpr (bn s)
  have nn : n ≠ 0 := dotProduct_self_eq_zero.not.mpr (ba s).2
  have bv : b ⬝ᵥ v = 0 := orth s
  have tang : b ⬝ᵥ j + n = 0 := by
    have der t := dotCLM.hasFDerivAt_of_bilinear (bdf t).hasFDerivAt (adf t).hasFDerivAt
    have eqn := (axis_field_trace_const_iff curve tangent bn
      (fun t => (der t).differentiableAt)).mp
      (fun t => (orth t).trans (orth 0).symm) s
    rw [(der s).fderiv] at eqn
    exact eqn
  have rate : d = 2*(v ⬝ᵥ j) := by
    have der := dotCLM.hasFDerivAt_of_bilinear (adf s).hasFDerivAt (adf s).hasFDerivAt
    change fderiv ℝ (fun y => dotCLM (A y) (A y)) (γ s) b = _
    rw [der.fderiv]
    change v ⬝ᵥ j + j ⬝ᵥ v = 2*(v ⬝ᵥ j)
    rw [dotProduct_comm j v,two_mul]
  have gval : g (γ s) = (2:ℝ) • v := by
    change g (γ s) = (2:ℝ) • A (γ s)
    rw [ag s,smul_smul]; norm_num
  have jval : fderiv ℝ g (γ s) b = (2:ℝ) • j := by
    have der (t : ℝ) := (gdf t).hasFDerivAt.sub ((adf t).hasFDerivAt.const_smul (2:ℝ))
    have zg (t : ℝ) : g (γ t) - (2:ℝ) • A (γ t) = 0 := by
      rw [ag,smul_smul]; norm_num
    have eqn := (axis_field_trace_const_iff curve tangent bn
      (fun t => (der t).differentiableAt)).mp (fun t => (zg t).trans (zg 0).symm) s
    rw [(der s).fderiv] at eqn
    exact sub_eq_zero.mp eqn
  have twist : magneticAxisTorsion B (γ s) = (N ⬝ᵥ j)/(h*n) := by
    change ((b ×₃ g (γ s)) ⬝ᵥ fderiv ℝ g (γ s) b)/(h*(g (γ s) ⬝ᵥ g (γ s))) = _
    rw [jval,gval,map_smul,smul_dotProduct,dotProduct_smul,smul_dotProduct,dotProduct_smul]
    simp only [smul_eq_mul]
    change (2*(2*(N ⬝ᵥ j)))/(h*(2*(2*n))) = _
    field_simp
    ring
  have wt : b ⬝ᵥ W = 0 := by
    change b ⬝ᵥ (h • j+n • b) = 0
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul]
    change h*(b ⬝ᵥ j) + n*h = 0
    linear_combination h*tang
  have va : v ⬝ᵥ W = h*(v ⬝ᵥ j) := by
    change v ⬝ᵥ (h • j+n • b) = _
    simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_comm v b,bv,mul_zero,add_zero]
  have nw : N ⬝ᵥ W = h*(N ⬝ᵥ j) := by
    change N ⬝ᵥ (h • j+n • b) = _
    have nb : N ⬝ᵥ b = 0 := (dotProduct_comm ..).trans (dot_self_cross b v)
    simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,nb,mul_zero,add_zero]
  have split := congrArg (fun u : V => u ⬝ᵥ W) (normal_plane_expansion bv wt)
  change ((h*n) • W) ⬝ᵥ W = ((h*(v ⬝ᵥ W)) • v + (N ⬝ᵥ W) • N) ⬝ᵥ W at split
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,va,nw] at split
  change 4*n*(W ⬝ᵥ W) = h^2*d^2 + 4*h^3*n^2*(magneticAxisTorsion B (γ s))^2
  rw [rate,twist]
  field_simp [hn,nn]
  linear_combination 4 * h * n^2 * split

/-- The two scalar observations separate the two independent directions at a mark. -/
theorem strongQS_axis_jerk_zero_iff {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {x : V} (hx : x ∈ closure Ω) (hz : grad ψ x = 0) :
    axisJerk B x = 0 ↔
      fderiv ℝ (strength (material B B)) x (B x) = 0 ∧ magneticAxisTorsion B x = 0 := by
  let A := material B B
  let h := strength B x
  let n := strength A x
  let d := fderiv ℝ (strength A) x (B x)
  let θ := magneticAxisTorsion B x
  let W := axisJerk B x
  obtain ⟨_,H,_,Hp,geo⟩ := strongQS_axis_geometry ho he hq
  have point := geo x hx hz
  have hp : 0 < h := by change 0 < B x ⬝ᵥ B x; rw [point.2.1]; exact Hp
  have np : 0 < n := by
    change 0 < A x ⬝ᵥ A x
    exact lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_self_nonneg ((A x) j))
      (Ne.symm (dotProduct_self_eq_zero.not.mpr point.2.2.2))
  have identity : 4*n*(W ⬝ᵥ W) = h^2*d^2+4*h^3*n^2*θ^2 :=
    strongQS_axis_jerk_square ho he hq hx hz
  change W = 0 ↔ d = 0 ∧ θ = 0
  constructor
  · intro j
    rw [j,zero_dotProduct,mul_zero] at identity
    have a0 : 0 ≤ h^2*d^2 := by positivity
    have a1 : 0 ≤ 4*h^3*n^2*θ^2 := by positivity
    have m0 : h^2*d^2 = 0 := by linarith only [identity,a0,a1]
    have m1 : (4*h^3*n^2)*θ^2 = 0 := by linarith only [identity,a0,a1]
    exact ⟨pow_eq_zero ((mul_eq_zero.mp m0).resolve_left (by positivity)),
      pow_eq_zero ((mul_eq_zero.mp m1).resolve_left (by positivity))⟩
  · rintro ⟨hd,hθ⟩
    simp only [hd,hθ,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at identity
    exact dotProduct_self_eq_zero.mp ((mul_eq_zero.mp identity).resolve_left (by positivity))

/-- An entire positive-radius circle is characterized by scalar magnetic readings
at exactly the marks detected by the Cartesian field. -/
theorem strongQS_axis_circle_iff_scalar_observations {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    (∃ a c : V, ∃ r : ℝ, a ≠ 0 ∧ 0 < r ∧ ∀ y : V,
      (y ∈ closure Ω ∧ grad ψ y = 0) ↔ a ⬝ᵥ (y-c) = 0 ∧ (y-c) ⬝ᵥ (y-c) = r) ↔
    ∀ y ∈ closure Ω, delta B y ≠ 0 ∧ alongB B y = 0 ∧ secondAlong B y = 0 →
      fderiv ℝ (strength (material B B)) y (B y) = 0 ∧ magneticAxisTorsion B y = 0 := by
  rw [strongQS_axis_circle_iff_jerk_zero ho he hq]
  constructor
  · intro all y hy mark
    have axis := (strongQS_intrinsic_axis ho he hq hy).mpr mark
    exact (strongQS_axis_jerk_zero_iff ho he hq hy axis).mp (all y hy axis)
  · intro all y hy axis
    exact (strongQS_axis_jerk_zero_iff ho he hq hy axis).mpr
      (all y hy ((strongQS_intrinsic_axis ho he hq hy).mp axis))

/-- One variation of the actual squared magnetic acceleration at a field-detected
axis mark excludes every admissible output for a realized equilibrium. -/
theorem magnetic_axis_acceleration_rate_refutes_ConjectureA {Ω : Set V} {B : Field} {p : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (realized : ∃ ψ u, StrongQS Ω B p ψ u)
    {x : V} (hx : x ∈ closure Ω) (mark : delta B x ≠ 0 ∧ alongB B x = 0 ∧ secondAlong B x = 0)
    (moving : fderiv ℝ (strength (material B B)) x (B x) ≠ 0) : ¬ConjectureA := by
  obtain ⟨ψ,u,hq⟩ := realized
  have axis := (strongQS_intrinsic_axis ho he hq hx).mpr mark
  apply axis_jerk_jet_refutes_ConjectureA ho he hq hx axis (n := 0)
  intro vanish
  exact moving ((strongQS_axis_jerk_zero_iff ho he hq hx axis).mp vanish).1

/-- At arbitrary parameter speed and orientation, the magnetic acceleration
observation measures exactly the change in the squared Frenet curvature. -/
theorem strongQS_axis_frenet_curvature_rate {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {γ : ℝ → V} (curve : AxisParam γ) (hin : range γ ⊆ Ω)
    (crit : ∀ x ∈ closure Ω, grad ψ x = 0 ↔ x ∈ range γ) (t : ℝ) :
    let x := γ t
    (B x ⬝ᵥ deriv γ t) * fderiv ℝ (strength (material B B)) x (B x) =
      strength B x ^ 3 * deriv (fun s => curveCurvature γ s ^ 2) t := by
  let A := material B B
  have mem s := subset_closure (hin (mem_range_self s))
  have zero s := (crit _ (mem s)).mpr (mem_range_self s)
  obtain ⟨_,H,_,hp,geo⟩ := strongQS_axis_geometry ho he hq
  have hval (s : ℝ) : strength B (γ s) = H := (geo _ (mem s) (zero s)).2.1
  have square (s : ℝ) : curveCurvature γ s ^ 2 = strength A (γ s) / H^2 := by
    let g := grad (strength B) (γ s)
    have g2 : g = (2:ℝ) • A (γ s) := by
      change g = (2:ℝ) • fderiv ℝ B (γ s) (B (γ s))
      rw [axis_acceleration ho he hq.flux (hin (mem_range_self s)) (zero s),smul_smul]
      norm_num [g]
    have gg : cartLength g ^ 2 = g ⬝ᵥ g :=
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (g i))
    rw [(strongQS_axis_frenet_from_field ho he hq curve hin crit s).1,hval]
    change (cartLength g / (2*H))^2 = _
    rw [div_pow,gg,g2,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    change (2*(2*(A (γ s) ⬝ᵥ A (γ s))))/(2*H)^2 = (A (γ s) ⬝ᵥ A (γ s))/H^2
    field_simp
    ring
  have bs := smoothAt_of_near he.smoothB (mem t)
  have ad : DifferentiableAt ℝ A (γ t) :=
    ((bs.fderiv_right (m := ∞) (by simp)).clm_apply bs).differentiableAt (by simp)
  have nd : DifferentiableAt ℝ (strength A) (γ t) :=
    (dotCLM.hasFDerivAt_of_bilinear ad.hasFDerivAt ad.hasFDerivAt).differentiableAt
  have h := (nd.hasFDerivAt.comp_hasDerivAt t
    (curve.1.differentiable (by simp) t).hasDerivAt).div_const (H^2)
  have eqn := h.deriv
  change deriv (fun s => strength A (γ s) / H^2) t = _ at eqn
  have rate : H^2 * deriv (fun s => curveCurvature γ s^2) t =
      fderiv ℝ (strength A) (γ t) (deriv γ t) := by
    rw [funext square,eqn,mul_comm,div_mul_cancel₀ _ (pow_ne_zero 2 hp.ne')]
  have hd := axis_param_normal_definite hq.flux curve hin zero
  obtain ⟨v,hv⟩ := flux_axis_tangency ho he hq.flux curve hin zero hd t
  have vdot : (B (γ t) ⬝ᵥ deriv γ t) * v = H := by
    calc (B (γ t) ⬝ᵥ deriv γ t) * v = B (γ t) ⬝ᵥ (v • deriv γ t) := by
           rw [dotProduct_smul,smul_eq_mul,mul_comm]
         _ = H := by rw [← hv]; exact hval t
  have vder := congrArg (fun z : V => fderiv ℝ (strength A) (γ t) z) hv
  simp only [map_smul,smul_eq_mul] at vder
  change (B (γ t) ⬝ᵥ deriv γ t)*fderiv ℝ (strength A) (γ t) (B (γ t)) =
    strength B (γ t)^3*deriv (fun s => curveCurvature γ s^2) t
  rw [vder,← mul_assoc,vdot,← rate,hval]
  ring

#print axioms strongQS_axis_frenet_curvature_rate
#print axioms strongQS_axis_jerk_square
#print axioms strongQS_axis_jerk_zero_iff
#print axioms strongQS_axis_circle_iff_scalar_observations
#print axioms magnetic_axis_acceleration_rate_refutes_ConjectureA
end QSR.Target
