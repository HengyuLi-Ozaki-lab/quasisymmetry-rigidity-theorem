import QSR.Release2.front_coupling.marked_period
import QSR.RegularFluxRotation
import QSR.Release2.mb.complete_continuity

/-! Identify the entire marked rotation circle with a true closed generator orbit. -/
noncomputable section
namespace QSR.FrontMark
open QSR.Target QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport
open QSR.CommutingFlows Matrix Set Filter Metric
open scoped Topology ContDiff NNReal
open private generator_total from QSR.TransverseFlux
open private rotate_deriv rotate_zero from QSR.Release2.front_coupling.marked_rotation

def generatorMultiple (a o : V) (u : Field) (x : V) : ℝ :=
  (K a o x ⬝ᵥ u x)/(u x ⬝ᵥ u x)

private theorem cross_dot_triple (b u r : V) : (b ×₃ u) ×₃ r=(b ⬝ᵥ r) • u-(u ⬝ᵥ r) • b := by
  funext i
  fin_cases i <;> simp [cross_apply,dotProduct,Fin.sum_univ_three] <;> ring

theorem common_tangent_is_generator {Ω : Set V} {B u : Field} {p ψ : Scalar} (dom : Domain Ω)
    (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {v : V}
    {x : V} (ix : x∈Ω) (regular : grad ψ x≠0) (changes : alongB B x≠0)
    (kt : fderiv ℝ (totalPressure p B) x v=0) (kf : fderiv ℝ ψ x v=0) :
    v=((v ⬝ᵥ u x)/(u x ⬝ᵥ u x)) • u x := by
  let r := grad (totalPressure p B) x
  have uT : u x ⬝ᵥ r=0 := (eval_grad ..).trans (generator_total dom eq qs ix)
  have bT : B x ⬝ᵥ r=alongB B x := (eval_grad ..).trans (total_along_field eq ix)
  have cross : grad ψ x ×₃ r=alongB B x • u x := by
    rw [←qs.crossEq x ix,cross_dot_triple,bT,uT,zero_smul,sub_zero]
  have alg := common_normal (b:=u x) ((eval_grad ..).trans kf) ((eval_grad ..).trans kt)
  change (u x ⬝ᵥ (grad ψ x ×₃ r)) • v=(v ⬝ᵥ u x) • (grad ψ x ×₃ r) at alg
  rw [cross,dotProduct_smul,smul_eq_mul,←smul_smul,smul_comm (v ⬝ᵥ u x)] at alg
  have un : u x≠0 := fun zero => regular (by rw [←qs.crossEq x ix,zero,map_zero])
  have un2 := dotProduct_self_eq_zero.not.mpr un
  have normed := smul_right_injective V changes alg
  apply smul_right_injective _ un2
  dsimp only
  rw [normed,smul_comm,smul_smul,div_mul_cancel₀ _ un2]

/-- Starting with one marked point on the true stopping level, the generator
is proportional to the nonzero Killing field on its entire rotation orbit.
The factor is continuous and nowhere zero, as required to use physical time. -/
theorem marked_generator_factor {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} (ax : a≠0) {α : ℝ} (axisValue : ∀ x∈closure Ω, grad ψ x=0 → ψ x=α)
    {y : V} (iy : y∈Ω) (pos : 0 < |ψ y-α|) (changes : alongB B y≠0)
    (covered : ∀ x∈Ω, |ψ x-α| < |ψ y-α| → variation (K a o) B x=0 ∧ act (K a o) ψ x=0) :
    let γ := fun t => rotate a o t y
    let c := fun t => generatorMultiple a o u (γ t)
    Continuous c ∧ (∀ t, c t≠0) ∧ ∀ t, γ t∈Ω ∧ ψ (γ t)=ψ y ∧
      HasDerivAt γ (c t • u (γ t)) t := by
  let γ := fun t => rotate a o t y
  let c := fun t => generatorMultiple a o u (γ t)
  change Continuous c ∧ (∀ t, c t≠0) ∧ ∀ t, γ t∈Ω ∧ ψ (γ t)=ψ y ∧ HasDerivAt γ (c t • u (γ t)) t
  have data (t : ℝ) := front_rotation_data dom eq qs axisValue iy pos covered t
  have dc (t : ℝ) : HasDerivAt γ (K a o (γ t)) t := rotate_deriv a o y t
  have reg (w : V) (iw : w∈Ω) (hw : ψ w=ψ y) : grad ψ w≠0 := fun z =>
    (sub_ne_zero.mp (abs_pos.mp pos)) (hw.symm.trans (axisValue w (subset_closure iw) z))
  have un (t : ℝ) : u (γ t)≠0 := fun z => reg _ (data t).1 (data t).2.1
    (by rw [←qs.crossEq _ (data t).1,z,map_zero])
  have isT (t : ℝ) : totalPressure p B (γ t)=totalPressure p B y := by
    obtain ⟨P,pr⟩ := qs.flux.pressureProfile
    change 2*p (γ t)+(B (γ t) ⬝ᵥ B (γ t))=2*p y+(B y ⬝ᵥ B y)
    rw [pr _ (subset_closure (data t).1),pr y (subset_closure iy),(data t).2.1,
      (data t).2.2.1,(tokamakTurn_rigid a t).1]
  have ct (t : ℝ) : DifferentiableAt ℝ (totalPressure p B) (γ t) := by
    have cl := subset_closure (data t).1
    have sb := (smoothAt_of_near eq.smoothB cl).differentiableAt (by simp)
    exact ((differentiableAt_const (2:ℝ)).mul ((smoothAt_of_near eq.smoothP cl).differentiableAt (by simp))).add
      ((dotCLM.differentiableAt.comp _ sb).clm_apply sb)
  have kf (t : ℝ) : fderiv ℝ ψ (γ t) (K a o (γ t))=0 := by
    have ds := ((smoothAt_of_near qs.flux.smoothFlux (subset_closure (data t).1)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t (dc t)
    exact ds.unique ((hasDerivAt_const t (ψ y)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => (data s).2.1))
  have kt (t : ℝ) : fderiv ℝ (totalPressure p B) (γ t) (K a o (γ t))=0 := by
    exact ((ct t).hasFDerivAt.comp_hasDerivAt t (dc t)).unique
      ((hasDerivAt_const t _).congr_of_eventuallyEq (Eventually.of_forall isT))
  have gq (t : ℝ) : alongB B (γ t)≠0 := by
    have idn : alongB B (γ t)=alongB B y := by
      rw [←total_along_field eq (data t).1,←total_along_field eq iy,←eval_grad,←eval_grad,
        (data t).2.2.1,(data t).2.2.2.2,(tokamakTurn_rigid a t).1]
    rwa [idn]
  have ratio (t : ℝ) : K a o (γ t)=c t • u (γ t) :=
    common_tangent_is_generator dom eq qs (data t).1 (reg _ (data t).1 (data t).2.1) (gq t) (kt t) (kf t)
  have vanish (q : V) (iq : q∈Ω) (lev : ψ q=ψ y) :
      variation (K a o) B q=0 ∧ act (K a o) ψ q=0 := by
    obtain ⟨b,d⟩ := tokamak_flux_defect_jets_on_level dom eq qs pos axisValue covered q iq (by rw [lev]) 0
    exact ⟨norm_eq_zero.mp (by simpa only [norm_iteratedFDeriv_zero,norm_zero] using congrArg norm b),
      norm_eq_zero.mp (by simpa only [norm_iteratedFDeriv_zero,norm_zero] using congrArg norm d)⟩
  have kn (t : ℝ) : K a o (γ t)≠0 := by
    apply rotation_nonzero_on_tangent_flux_leaf eq qs.flux (data t).1 ax (reg _ (data t).1 (data t).2.1)
    · filter_upwards [dom.isOpen.mem_nhds (data t).1] with q iq
      exact fun h => (vanish q iq (h.trans (data t).2.1)).2
    · exact sub_eq_zero.mp (vanish _ (data t).1 (data t).2.1).1
  refine ⟨continuous_iff_continuousAt.mpr (fun t => ?_),fun t h => kn t (by rw [ratio,h,zero_smul]),
    fun t => ⟨(data t).1,(data t).2.1,ratio t ▸ dc t⟩⟩
  have cu : ContinuousAt (fun s => u (γ s)) t :=
    (show ContinuousAt u (γ t) from (smoothAt_of_near qs.smoothU (subset_closure (data t).1)).continuousAt).comp (dc t).continuousAt
  have ck : ContinuousAt (fun s => K a o (γ s)) t :=
    (crossCLM a).continuous.continuousAt.comp ((dc t).continuousAt.sub continuousAt_const)
  have cp : Continuous (fun z : V×V => z.1 ⬝ᵥ z.2) :=
    (dotCLM.continuous.comp continuous_fst).clm_apply continuous_snd
  exact (cp.continuousAt.comp (ck.prodMk cu)).div (cp.continuousAt.comp (cu.prodMk cu))
    (dotProduct_self_eq_zero.not.mpr (un t))

#print axioms common_tangent_is_generator
#print axioms marked_generator_factor
end QSR.FrontMark
