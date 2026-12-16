import QSR.Release2.a3_turn.remaining_boundary

/-! A bilateral Cramer germ on the original physical collar. -/
noncomputable section
namespace QSR.FrontCramer.Turn
open QSR.LocalJet QSR.Target QSR.FrontCramer QSR.FluxTransport QSR.RotationVariation QSR.VacuumRank
open QSR.TokamakMeridionalObstruction Set Filter Matrix
open scoped Topology ContDiff
open private positive_strength total_smooth from QSR.Release2.a3_divergence.physical_cramer
open private grad_smooth from QSR.RankNecessity
open private generator_total from QSR.TransverseFlux
open private normal_one act_smooth from QSR.Release2.a3_turn.turn_intrinsic

private theorem amplitude_tangent {X : Field} {ψ f : Scalar} {x : V} (H η : ℝ→ℝ)
    (ds : DifferentiableAt ℝ ψ x) (df : DifferentiableAt ℝ f x) (dh : DifferentiableAt ℝ H (ψ x))
    (dη : DifferentiableAt ℝ η (ψ x)) (tan : act X ψ x=0) :
    act X (fun z => H (ψ z)+η (ψ z)*f z) x=η (ψ x)*act X f x := by
  have h := (dh.hasDerivAt.comp_hasFDerivAt x ds.hasFDerivAt).add
    ((dη.hasDerivAt.comp_hasFDerivAt x ds.hasFDerivAt).mul df.hasFDerivAt)
  change fderiv ℝ _ x (X x)=_
  rw [show fderiv ℝ (fun z => H (ψ z)+η (ψ z)*f z) x=_ from h.fderiv]
  change fderiv ℝ ψ x (X x)=0 at tan
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,tan,mul_zero,zero_add,add_zero]
  rfl

theorem amplitude_coefficient_germ {Ω : Set V} {B u : Field} {p ψ f : Scalar} (ho : Domain Ω)
    (he : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {x : V} (hx : x∈Ω) (reg : grad ψ x≠0)
    (η : ℝ→ℝ) (dη : Differentiable ℝ η) (sf : ∀ᶠ z in 𝓝 x,ContDiffAt ℝ ∞ f z)
    (qeq : labelQ B p =ᶠ[𝓝 x] fun z => η (ψ z)*value B f z)
    (nonzero : det B p ψ f x≠0) :
    CoefficientGerm B p ψ (act (eField B) (value B f) x/det B p ψ f x) (-value B f x/det B p ψ f x) x := by
  let E := eField B
  let N := fluxNormal ψ
  let v := value B f
  let T := totalPressure p B
  let q := labelQ B p
  let D := det B p ψ f
  let l (z : V) := act E v z/D z
  let m (z : V) := -v z/D z
  have regNear := (grad_smooth (smoothAt_of_near qs.flux.smoothFlux (subset_closure hx))).continuousAt.eventually_ne reg
  have sm (z : V) (iz : z∈Ω) (rz : grad ψ z≠0) (fz : ContDiffAt ℝ ∞ f z) :
      ContDiffAt ℝ ∞ v z ∧ ContDiffAt ℝ ∞ (act E v) z ∧ ContDiffAt ℝ ∞ D z := by
    have ⟨em,nm⟩ := frame_smooth he qs iz rz
    have tm := total_smooth he iz
    have vm := act_smooth em fz
    have vm' := act_smooth em vm
    exact ⟨vm,vm',((act_smooth nm tm).mul vm').sub (vm.mul (act_smooth nm (act_smooth em tm)))⟩
  have den := (sm x hx reg sf.self_of_nhds).2.2.continuousAt.eventually_ne nonzero
  refine ⟨l,m,rfl,rfl,?_⟩
  filter_upwards [ho.isOpen.mem_nhds hx,regNear,sf,den,qeq.eventuallyEq_nhds] with z iz rz fz dz eqn
  obtain ⟨vz,evz,sd⟩ := sm z iz rz fz
  refine ⟨evz.div sd dz,vz.neg.div sd dz,?_⟩
  have es := magnetic_flux_zero qs.flux iz
  have eqe : act E q z=η (ψ z)*act E v z := by
    change fderiv ℝ q z (E z)=_
    rw [eqn.fderiv_eq]
    simpa only [zero_add] using amplitude_tangent (X:=E) (fun _ => 0) η (smoothAt_of_near qs.flux.smoothFlux (subset_closure iz) |>.differentiableAt (by simp))
      (vz.differentiableAt (by simp)) (differentiableAt_const 0) (dη _) es
  apply frame_ext he qs iz rz
  · change act N ψ z=l z*act N T z+m z*act N q z
    rw [normal_one rz]
    change 1=act E v z/D z*act N T z+ (-v z/D z)*act N q z
    field_simp [dz]
    change act N T z*act E v z-v z*act N q z=_
    ring
  · change act E ψ z=l z*act E T z+m z*act E q z
    rw [es,eqe]
    change 0=act E v z/D z*q z+(-v z/D z)*(η (ψ z)*act E v z)
    rw [show q z=η (ψ z)*v z from eqn.self_of_nhds]
    ring
  · change act u ψ z=l z*act u T z+m z*act u q z
    rw [show act u ψ z=0 from (interior_identities ho he qs iz).1,show act u T z=0 from generator_total ho he qs iz,
      show act u q z=0 from (generator_preserves_labelQ ho he qs iz).2]
    ring

#print axioms amplitude_coefficient_germ
end QSR.FrontCramer.Turn
