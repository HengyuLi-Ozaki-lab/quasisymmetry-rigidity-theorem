import QSR.TokamakNondegenerateTheorem
import QSR.TransverseFlux

/-! Euclidean axial height detects a nonzero rotation-flux cross product
on every complete regular level, including the physical wall. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport
open QSR.TokamakMeridionalObstruction Matrix Set Filter
open scoped Topology ContDiff
open private generator_total from QSR.TransverseFlux
open private constrained_deriv_zero from QSR.TokamakMeridionalObstruction
open private parallel_of_cross from QSR.AxisStrength

private theorem acceleration_orthogonal {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∀ x ∈ closure Ω, u x ⬝ᵥ fderiv ℝ B x (B x) = 0 := by
  have interior : EqOn (fun x => u x ⬝ᵥ fderiv ℝ B x (B x)) (fun _ => 0) Ω := by
    intro x hx
    have h := generator_total ho he hq hx
    change fderiv ℝ (totalPressure p B) x (u x) = 0 at h
    rw [←eval_grad,equilibrium_total_pressure_acceleration he hx,dotProduct_smul,smul_eq_mul] at h
    change _ = (0:ℝ)
    linarith
  have c : ContinuousOn (fun x => u x ⬝ᵥ fderiv ℝ B x (B x)) (closure Ω) := by
    intro x hx
    have hb := smoothAt_of_near he.smoothB hx
    have hu := smoothAt_of_near hq.smoothU hx
    exact ((dotCLM.contDiff.contDiffAt.comp x hu).clm_apply
      ((hb.fderiv_right (m:=∞) (by simp)).clm_apply hb)).continuousAt.continuousWithinAt
  exact interior.of_subset_closure c continuousOn_const subset_closure Subset.rfl

/-- This includes a zero of the rotation. No division by the rotation, by the
transverse flux, or by the generator pairing is used. -/
theorem strongQS_axial_derivative_zero_of_parallel {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {a o x : V} (hx : x∈closure Ω) (comm : variation (K a o) B x=0)
    (par : B x ×₃ K a o x=0) : a ⬝ᵥ grad ψ x=0 := by
  have cb : ContinuousOn (fun y => B y ×₃ u y) (closure Ω) := by
    intro y hy
    exact ((crossCLM.contDiff.contDiffAt.comp y (smoothAt_of_near he.smoothB hy)).clm_apply
      (smoothAt_of_near hq.smoothU hy)).continuousAt.continuousWithinAt
  have cg : ContinuousOn (grad ψ) (closure Ω) := by
    intro y hy
    exact (coordGradient.contDiff.contDiffAt.comp y
      ((smoothAt_of_near hq.flux.smoothFlux hy).fderiv_right (m:=∞) (by simp))).continuousAt.continuousWithinAt
  have cross : EqOn (fun y => B y ×₃ u y) (grad ψ) Ω := hq.crossEq
  have eqn := cross.of_subset_closure cb cg subset_closure Subset.rfl hx
  have scale := parallel_of_cross (he.nonzero x hx) par
  have h := sub_eq_zero.mp comm
  have rot : fderiv ℝ (K a o) x = crossCLM a :=
    ((crossCLM a).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const o)).fderiv
  change fderiv ℝ B x (K a o x)=fderiv ℝ (K a o) x (B x) at h
  rw [scale,map_smul,rot] at h
  have cyc : a ⬝ᵥ (B x ×₃ u x) = u x ⬝ᵥ (a ×₃ B x) := by
    simp [dotProduct,cross_apply,Fin.sum_univ_three]; ring
  rw [← eqn,cyc,show a ×₃ B x = _ from h.symm,dotProduct_smul,
    acceleration_orthogonal ho he hq x hx,smul_zero]

/-- Axial height extrema give a closed condition on the gradient. Its flux
image is compact, so the same condition holds on a point of the outer wall. -/
theorem flux_axially_aligned_mark {Ω : Set V} {B : Field} {p ψ : Scalar}
    (ho : Domain Ω) (f : Flux Ω B p ψ) (a : V) {x : V} (hx : x∈closure Ω) :
    ∃ y∈closure Ω, ψ y=ψ x ∧
      (a ⬝ᵥ a)*(grad ψ y ⬝ᵥ grad ψ y)=(a ⬝ᵥ grad ψ y)^2 := by
  classical
  let E := {y∈closure Ω | (a ⬝ᵥ a)*(grad ψ y ⬝ᵥ grad ψ y)=(a ⬝ᵥ grad ψ y)^2}
  have cp : ContinuousOn ψ (closure Ω) := fun y hy =>
    (smoothAt_of_near f.smoothFlux hy).continuousAt.continuousWithinAt
  have cg (y : V) (hy : y∈closure Ω) : ContDiffAt ℝ ∞ (grad ψ) y :=
    coordGradient.contDiff.contDiffAt.comp y ((smoothAt_of_near f.smoothFlux hy).fderiv_right (m:=∞) (by simp))
  have clE : IsClosed E := isClosed_closure.isClosed_eq
    (fun y hy => (contDiffAt_const.mul ((dotCLM.contDiff.contDiffAt.comp y (cg y hy)).clm_apply
      (cg y hy))).continuousAt.continuousWithinAt)
    (fun y hy => (((dotCLM a).contDiff.contDiffAt.comp y (cg y hy)).pow 2).continuousAt.continuousWithinAt)
  have compact := ho.bounded.isCompact_closure
  have eSub : E⊆closure Ω := fun _ hy => hy.1
  have image := (compact.of_isClosed_subset clE eSub).image_of_continuousOn (cp.mono eSub)
  obtain ⟨_,b,_,ends⟩ := tokamak_flux_endpoints ho f
  have interior : MapsTo ψ Ω (ψ '' E) := by
    intro z hz
    let S := {y∈closure Ω | ψ y=ψ z}
    have sc : IsClosed S := isClosed_closure.isClosed_eq cp continuousOn_const
    have ss : S⊆closure Ω := fun _ hy => hy.1
    have non : z∈S := ⟨subset_closure hz,rfl⟩
    obtain ⟨y,hy,lo⟩ := (compact.of_isClosed_subset sc ss).exists_isMinOn ⟨z,non⟩ (dotCLM a).continuous.continuousOn
    refine ⟨y,⟨hy.1,?_⟩,hy.2⟩
    by_cases crit : grad ψ y=0
    · simp [crit]
    have inside : y∈Ω := by
      by_contra no
      have fr : y∈frontier Ω := ⟨hy.1,by simpa only [ho.isOpen.interior_eq] using no⟩
      have atWall := (ends z (subset_closure hz)).2.1.mp (hy.2.symm.trans ((ends y hy.1).2.1.mpr fr))
      exact atWall.2 (ho.isOpen.interior_eq.symm ▸ hz)
    let g := grad ψ y
    let v := (g ⬝ᵥ g) • a - (a ⬝ᵥ g) • g
    have tang : fderiv ℝ ψ y v=0 := by
      rw [← eval_grad]
      simp [v,g,sub_dotProduct,smul_dotProduct]; ring
    have least : IsLocalMinOn (dotCLM a) {w | ψ w=ψ y} y := by
      change ∀ᶠ w in 𝓝[{w | ψ w=ψ y}] y, _
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.isOpen.mem_nhds inside)] with w hw hwΩ
      exact lo (show w∈S from ⟨subset_closure hwΩ,hw.trans hy.2⟩)
    have d := constrained_deriv_zero (dotCLM a).contDiff.contDiffAt
      (smoothAt_of_near f.smoothFlux hy.1) crit tang least
    rw [(dotCLM a).hasFDerivAt.fderiv] at d
    change a ⬝ᵥ v=0 at d
    simp only [v,dotProduct_sub,dotProduct_smul,smul_eq_mul] at d
    change (a ⬝ᵥ a)*(g ⬝ᵥ g)=(a ⬝ᵥ g)^2
    nlinarith only [d]
  have covered := interior.closure_of_continuousOn cp hx
  rw [image.isClosed.closure_eq] at covered
  obtain ⟨y,hy,eqn⟩ := covered
  exact ⟨y,hy.1,eqn,hy.2⟩

theorem strongQS_rotation_cross_mark_on_closed_level {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {a o : V} (ha : a≠0) (comm : ∀ y∈closure Ω, variation (K a o) B y=0)
    {x : V} (hx : x∈closure Ω) (reg : grad ψ x≠0) :
    ∃ y∈closure Ω, ψ y=ψ x ∧ B y ×₃ K a o y≠0 := by
  obtain ⟨y,hy,lev,gram⟩ := flux_axially_aligned_mark ho hq.flux a hx
  obtain ⟨α,_,_,ends⟩ := tokamak_flux_endpoints ho hq.flux
  have nz : grad ψ y≠0 := fun z => reg ((ends x hx).1.mp (lev.symm.trans ((ends y hy).1.mpr z)))
  refine ⟨y,hy,lev,fun par => ?_⟩
  have orth := strongQS_axial_derivative_zero_of_parallel ho he hq hy (comm y hy) par
  rw [orth,zero_pow (by decide),mul_eq_zero] at gram
  exact gram.elim (dotProduct_self_eq_zero.not.mpr ha) (dotProduct_self_eq_zero.not.mpr nz)

#print axioms strongQS_axial_derivative_zero_of_parallel
#print axioms flux_axially_aligned_mark
#print axioms strongQS_rotation_cross_mark_on_closed_level
end QSR.Target
