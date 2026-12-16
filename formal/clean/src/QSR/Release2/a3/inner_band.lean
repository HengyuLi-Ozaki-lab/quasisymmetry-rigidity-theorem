import QSR.Release2.a3.graded_front

/-! A zero-pairing stopping level whose first two strength jets are constant
has a genuinely isodynamic open band on its already symmetric side. -/
noncomputable section
namespace QSR.GradedFront
open QSR.LocalJet QSR.Target QSR.Rotation QSR.RotationVariation QSR.FluxTransport
open QSR.TransverseFlux QSR.TokamakMeridionalObstruction Set Matrix Filter
open scoped Topology ContDiff
open private rotation_smooth rotation_kills from QSR.Release2.md.coefficient
open private derivative_on_level from QSR.RegularFluxRotation
open private parallel_of_cross_zero from QSR.Release2.a1.flux_coefficient

/-- Polynomial numerator of the field-parallel component of K after
subtracting its flux coefficient times u. It stays smooth on the axis. -/
def bandDet (B u : Field) (ψ : Scalar) (a o x : V) : ℝ :=
  (grad ψ x ⬝ᵥ grad ψ x) * (B x ⬝ᵥ K a o x) -
    ((B x ×₃ K a o x) ⬝ᵥ grad ψ x) * (B x ⬝ᵥ u x)

private theorem pairing_cov {Ω : Set V} {B : Field} {p : Scalar}
    (he : Equilibrium Ω B p) {x : V} (hx : x∈closure Ω) {a o : V}
    (comm : variation (K a o) B x=0) :
    grad (pairing B (K a o)) x = -(curl (fieldJet B x) ×₃ K a o x) ∧
      fderiv ℝ (strength B) x (K a o x)=0 := by
  have db := (smoothAt_of_near he.smoothB hx).differentiableAt (by simp)
  have dk := (rotation_smooth a o).differentiable (by simp) x
  have br : bracket (B x) (K a o x) (fieldJet B x) (fieldJet (K a o) x)=0 := by
    simpa [bracket,eval_fieldJet,variation] using comm
  have q := q3_identity (B x) (K a o x) (fieldJet B x) (fieldJet (K a o) x)
  rw [rotation_kills a o Ω x hx,br] at q
  simp only [Matrix.zero_mulVec,smul_zero,add_zero] at q
  have cov : curl (fieldJet B x) ×₃ K a o x + grad (pairing B (K a o)) x=0 := by
    simpa only [pairing,q3,←grad_dot db dk] using q
  exact ⟨eq_neg_of_add_eq_zero_right cov, (preservation_values ⟨db,dk,sub_eq_zero.mp comm,cov⟩).2⟩

/-- At a single regular level with zero original pairing, pointwise
rotation tangency and commutation imply constancy of the rotation pairing. -/
theorem endpoint_rotation_pairing {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (q : StrongQS Ω B p ψ u) {z a o : V}
    (iz : z∈Ω) (rz : grad ψ z≠0)
    (trace : ∀ y∈level Ω ψ z, variation (K a o) B y=0 ∧ act (K a o) ψ y=0)
    (zeroC : vanishes Ω ψ (pairing B u) z) : constant Ω ψ (pairing B (K a o)) z := by
  obtain ⟨_,inside,regular⟩ := tokamak_regular_level_geometry ho q.flux iz rz
  obtain ⟨P,pf⟩ := q.flux.pressureProfile
  have whole := @strongQS_scalar_constant_on_regular_level Ω B u p ψ (pairing B (K a o)) ho he q z iz rz
  apply fun y hy => whole ?_ ?_ y hy.1 hy.2
  · intro y hy
    exact (dotCLM.differentiableAt.comp y ((smoothAt_of_near he.smoothB hy.1).differentiableAt (by simp))).clm_apply
      ((rotation_smooth a o).differentiable (by simp) y)
  · intro y hy
    have kt := (trace y hy).2
    have g := (pairing_cov he hy.1 (trace y hy).1).1
    have dψ : fderiv ℝ ψ y≠0 := by
      intro e
      exact regular y hy (funext fun i => by simp [grad,e])
    have dC := (dotCLM.differentiableAt.comp y ((smoothAt_of_near q.smoothU hy.1).differentiableAt (by simp))).clm_apply
      ((smoothAt_of_near he.smoothB hy.1).differentiableAt (by simp))
    have dKC := derivative_on_level (f:=fun y => u y ⬝ᵥ B y) ((smoothAt_of_near q.flux.smoothFlux hy.1).hasStrictFDerivAt (by simp))
      dψ dC (by filter_upwards [ho.isOpen.mem_nhds (inside hy)] with v iv eq using
        (dotProduct_comm ..).trans (zeroC v ⟨subset_closure iv,eq.trans hy.2⟩)) kt
    have kp : fderiv ℝ p y (K a o y)=0 := by
      rw [(regular_pressure_profile ho he q.flux (inside hy) pf dψ).2,ContinuousLinearMap.smul_apply]
      change _ * act (K a o) ψ y = 0
      rw [kt,mul_zero]
    have cross (v j k : V) : v ⬝ᵥ -(j ×₃ k) = k ⬝ᵥ (j ×₃ v) := by
      simp [cross_apply,dotProduct,Fin.sum_univ_three]; ring
    constructor
    · rw [←eval_grad,g,cross,he.force y (inside hy),eval_grad,kp]
    · rw [←eval_grad,g,cross,eq_neg_of_add_eq_zero_left (q.covectorEq y (inside hy)),dotProduct_neg,eval_grad,dKC,neg_zero]

private theorem along_zero_of_det {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (q : StrongQS Ω B p ψ u) {x a o : V} (ix : x∈Ω)
    (comm : variation (K a o) B x=0) (tang : act (K a o) ψ x=0)
    (nd : bandDet B u ψ a o x ≠ 0) : alongB B x=0 := by
  let A := rotationFluxCoefficient B ψ a o x
  have reg : grad ψ x≠0 := by intro e; simp [bandDet,e] at nd
  have factor := rotationFluxCoefficient_factor reg (q.flux.fieldTangent x ix) tang
  have vanish : B x ×₃ (K a o x-A • u x)=0 := by
    rw [map_sub,map_smul,q.crossEq x ix,factor,sub_self]
  obtain ⟨r,rv⟩ := parallel_of_cross_zero (he.nonzero x (subset_closure ix)) vanish
  have rn : r≠0 := by
    intro e
    have eq := sub_eq_zero.mp (rv.symm.trans (by rw [e,zero_smul]))
    apply nd
    rw [bandDet,eq,dotProduct_smul,map_smul,q.crossEq x ix,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    ring
  have uh : fderiv ℝ (strength B) x (u x)=0 := (interior_identities ho he q ix).2.2.1
  have h := congrArg (fderiv ℝ (strength B) x) rv
  rw [map_sub,map_smul,map_smul,(pairing_cov he (subset_closure ix) comm).2,
    uh,smul_zero,sub_zero,smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left rn

private theorem bandDet_cont {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (he : Equilibrium Ω B p) (q : StrongQS Ω B p ψ u) {a o x : V} (hx : x∈closure Ω) :
    ContinuousAt (bandDet B u ψ a o) x := by
  have n := coordGradient.contDiff.contDiffAt.comp x ((smoothAt_of_near q.flux.smoothFlux hx).fderiv_right (m:=∞) (by simp))
  have b := smoothAt_of_near he.smoothB hx
  have k := (rotation_smooth a o).contDiffAt (x:=x)
  have u' := smoothAt_of_near q.smoothU hx
  have cross := (crossCLM.contDiff.contDiffAt.comp x b).clm_apply k
  exact ((((dotCLM.contDiff.contDiffAt.comp x n).clm_apply n).mul
    ((dotCLM.contDiff.contDiffAt.comp x b).clm_apply k)).sub
    (((dotCLM.contDiff.contDiffAt.comp x cross).clm_apply n).mul
      ((dotCLM.contDiff.contDiffAt.comp x b).clm_apply u'))).continuousAt

/-- The flux interval uses actual, nonempty complete levels. The strength
constant may depend on the level. The one-sided direction is independent
of the orientation of the input flux. -/
def InnerIsoBand (Ω : Set V) (B : Field) (ψ : Scalar) (α : ℝ) (w : V) : Prop :=
  ∃ ε : ℝ, 0<ε ∧ ∀ s : ℝ, |s-ψ w| < ε → |s-α| < |ψ w-α| →
    ∃ z∈Ω, ψ z=s ∧ grad ψ z≠0 ∧ constant Ω ψ (strength B) z

theorem zero_pairing_inner_isodynamic_band {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (q : StrongQS Ω B p ψ u) {a o w : V} {α : ℝ}
    (an : a≠0) (side : LowerSide Ω B ψ a o α w)
    (zeroC : vanishes Ω ψ (pairing B u) w)
    (h₀ : constant Ω ψ (strength B) w) (h₁ : constant Ω ψ (normalJet ψ (strength B) 1) w) :
    InnerIsoBand Ω B ψ α w := by
  obtain ⟨compact,inside,regular⟩ := tokamak_regular_level_geometry ho q.flux side.inside side.regular
  have trace (x : V) (hx : x∈level Ω ψ w) : x∈symmetrySet B ψ a o := by
    obtain ⟨b,f⟩ := tokamak_flux_defect_jets_on_level (a:=a) (o:=o) ho he q side.away side.axisValue
      (fun y hy lt => show y∈symmetrySet B ψ a o from mem_of_mem_nhds (side.lower y (subset_closure hy) lt)) x (inside hx) (by rw [hx.2]) 0
    exact ⟨norm_eq_zero.mp (by simpa only [norm_iteratedFDeriv_zero,norm_zero] using congrArg norm b),
      norm_eq_zero.mp (by simpa only [norm_iteratedFDeriv_zero,norm_zero] using congrArg norm f)⟩
  have I := endpoint_rotation_pairing ho he q side.inside side.regular trace zeroC
  have nz : pairing B (K a o) w≠0 := by
    intro e
    exact no_double_zero_constant_strength_jets ho he q compact ⟨w,subset_closure side.inside,rfl⟩ inside
      (fun x hx => by filter_upwards [ho.isOpen.mem_nhds (inside hx)] with y hy eq using ⟨subset_closure hy,eq.trans hx.2⟩)
      (fun _ hx => hx.2) regular an (fun x hx => (trace x hx).2) (fun x hx => (trace x hx).1)
      zeroC (fun y hy => (I y hy).trans e) h₀ h₁
  let L := fun x => |ψ x-ψ w|+|bandDet B u ψ a o x|
  have cont : ContinuousOn L (closure Ω) := fun x hx =>
    (((smoothAt_of_near q.flux.smoothFlux hx).continuousAt.sub continuousAt_const).abs.add
      (bandDet_cont he q hx).abs).continuousWithinAt
  obtain ⟨m,hm,minim⟩ := ho.bounded.isCompact_closure.exists_isMinOn ho.isConnected.nonempty.closure cont
  have lm : 0<L m := by
    by_cases eq : ψ m=ψ w
    · have mem : m∈level Ω ψ w := ⟨hm,eq⟩
      have im : B m ⬝ᵥ K a o m≠0 := (I m mem).trans_ne nz
      have zm : B m ⬝ᵥ u m=0 := zeroC m mem
      have dm : bandDet B u ψ a o m≠0 := by
        simp only [bandDet,zm,mul_zero,sub_zero]
        exact mul_ne_zero (dotProduct_self_eq_zero.not.mpr (regular m mem)) im
      simpa [L,eq] using abs_pos.mpr dm
    · exact add_pos_of_pos_of_nonneg (abs_pos.mpr (sub_ne_zero.mpr eq)) (abs_nonneg _)
  have nonzero (x : V) (hx : x∈closure Ω) (close : |ψ x-ψ w|<L m) : bandDet B u ψ a o x≠0 := by
    intro e
    have bound := minim hx
    change L m ≤ |ψ x-ψ w|+|bandDet B u ψ a o x| at bound
    rw [e,abs_zero,add_zero] at bound
    exact (not_lt_of_ge bound) close
  have sur : LinearMap.range (fderiv ℝ ψ w).toLinearMap = ⊤ := by
    apply Module.Dual.range_eq_top_of_ne_zero
    intro eq
    exact side.regular (funext fun i => LinearMap.congr_fun eq (basisVec i))
  have rangeNear : ψ '' Ω ∈ 𝓝 (ψ w) := by
    rw [←((smoothAt_of_near q.flux.smoothFlux (subset_closure side.inside)).hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj sur]
    exact image_mem_map (ho.isOpen.mem_nhds side.inside)
  obtain ⟨δ,δp,realize⟩ := Metric.mem_nhds_iff.mp rangeNear
  refine ⟨min δ (L m),lt_min δp lm,?_⟩
  intro s close lower
  obtain ⟨z,iz,sz⟩ := realize (show s∈Metric.ball (ψ w) δ by simpa [Real.dist_eq] using (lt_min_iff.mp close).1)
  have nd (y : V) (hy : y∈closure Ω) (eq : ψ y=s) := nonzero y hy (eq ▸ (lt_min_iff.mp close).2)
  have rz : grad ψ z≠0 := by
    intro e
    exact nd z (subset_closure iz) sz (by simp [bandDet,e])
  refine ⟨z,iz,sz,rz,?_⟩
  obtain ⟨_,inZ,_⟩ := tokamak_regular_level_geometry ho q.flux iz rz
  have whole := @strongQS_scalar_constant_on_regular_level Ω B u p ψ (strength B) ho he q z iz rz
  apply fun y hy => whole ?_ ?_ y hy.1 hy.2
  · intro y hy
    have db := (smoothAt_of_near he.smoothB hy.1).differentiableAt (by simp)
    exact (dotCLM.differentiableAt.comp y db).clm_apply db
  · intro y hy
    have curr := hy.2.trans sz
    have sym := mem_of_mem_nhds (side.lower y hy.1 (curr ▸ lower))
    exact ⟨along_zero_of_det ho he q (inZ hy) sym.1 sym.2 (nd y hy.1 curr),
      (interior_identities ho he q (inZ hy)).2.2.1⟩

/-- The graded finite-C/all-flat-strength leaf need only be crossed for
fronts with a complete physical isodynamic band already on the inner side. -/
theorem finiteC_flatH_crosses_iff_inner_band {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (q : StrongQS Ω B p ψ u) {a o : V} (an : a≠0) :
    Crosses Ω B ψ a o (fun w => finiteC Ω B u ψ w ∧ flatH Ω B ψ w) ↔
      ∀ α w, LowerSide Ω B ψ a o α w → finiteC Ω B u ψ w → flatH Ω B ψ w →
        InnerIsoBand Ω B ψ α w → symmetrySet B ψ a o∈𝓝 w := by
  constructor
  · exact fun cross α w side cf hf _ => cross α w side ⟨cf,hf⟩
  · rintro pass α w side ⟨cf,hf⟩
    apply pass α w side cf hf
    obtain ⟨j,jp,lower,_⟩ := cf
    exact zero_pairing_inner_isodynamic_band ho he q an side (lower 0 jp) (hf 0) (hf 1)

#print axioms endpoint_rotation_pairing
#print axioms zero_pairing_inner_isodynamic_band
#print axioms finiteC_flatH_crosses_iff_inner_band
end QSR.GradedFront
