import FrontZero18
import Normal18

/-! The rotational flux coefficient is constant on the stopping level.
The differentiated factorization is taken on the open inner side and
continued to the level. No outer symmetry is used. -/
noncomputable section
namespace QSR.DC
open QSR.Target QSR.LocalJet QSR.GradedFront QSR.Rotation QSR.RotationVariation
open QSR.FluxTransport QSR.TokamakMeridionalObstruction QSR.VacuumRank Matrix Filter Set
open scoped Topology ContDiff
open private parallel_of_cross_zero curl_scale_gradient from QSR.Release2.a1.flux_coefficient

variable {Ω : Set V} {B u : Target.Field} {p ψ : Scalar} {a o w : V} {α : ℝ}
  (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
  (side : LowerSide Ω B ψ a o α w)
include ho he hq side

theorem front_factor_jet (x : V) (hx : x ∈ level Ω ψ w) :
    fieldJet (fun y => B y ×₃ K a o y) x =
      fieldJet (fun y => rotationFluxCoefficient B ψ a o y • grad ψ y) x := by
  let A := rotationFluxCoefficient B ψ a o
  let U := fun y => B y ×₃ K a o y
  let W := fun y => A y • grad ψ y
  obtain ⟨_,inside,regular⟩ := tokamak_regular_level_geometry ho hq.flux side.inside side.regular
  have hp := smoothAt_of_near hq.flux.smoothFlux hx.1
  have hn : ContDiffAt ℝ ∞ (grad ψ) x :=
    coordGradient.contDiff.contDiffAt.comp x (hp.fderiv_right (m:=∞) (by simp))
  have hk : ContDiff ℝ ∞ (K a o) := (crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)
  have su : ContDiffAt ℝ ∞ U x :=
    (crossCLM.contDiff.contDiffAt.comp x (smoothAt_of_near he.smoothB hx.1)).clm_apply hk.contDiffAt
  have sw : ContDiffAt ℝ ∞ W x :=
    (rotationFluxCoefficient_smooth he hq.flux hx.1 (regular x hx)).smul hn
  have reached := tokamak_regular_flux_front_closure ho.isOpen (inside hx) hp.continuousAt
    (show 0 < |ψ x - α| by rw [hx.2]; exact side.away) (regular x hx)
  have jets : fderiv ℝ U x = fderiv ℝ W x := by
    apply tendsto_nhds_unique_of_frequently_eq
      (su.fderiv_right (m:=∞) (by simp)).continuousAt
      (sw.fderiv_right (m:=∞) (by simp)).continuousAt
    apply ((mem_closure_iff_frequently.mp reached).and_eventually
      (hn.continuousAt.eventually_ne (regular x hx))).mono
    rintro y ⟨⟨hy,lt⟩,ny⟩
    have less : |ψ y - α| < |ψ w - α| := by rw [← hx.2]; exact lt
    have gn : ContinuousAt (grad ψ) y := coordGradient.continuous.continuousAt.comp
      ((smoothAt_of_near hq.flux.smoothFlux (subset_closure hy)).fderiv_right
        (m:=∞) (by simp)).continuousAt
    have localEq : U =ᶠ[𝓝 y] W := by
      filter_upwards [ho.isOpen.mem_nhds hy,gn.eventually_ne ny,
        side.lower y (subset_closure hy) less] with z hz nz sym
      exact rotationFluxCoefficient_factor nz (hq.flux.fieldTangent z hz) sym.2
    exact localEq.fderiv_eq
  change fieldJet U x = fieldJet W x
  unfold fieldJet
  rw [jets]

theorem front_flux_tangent (x : V) (hx : x ∈ level Ω ψ w) {v : V}
    (hv : v ⬝ᵥ grad ψ x = 0) : fderiv ℝ (rotationFluxCoefficient B ψ a o) x v = 0 := by
  let A := rotationFluxCoefficient B ψ a o
  obtain ⟨_,inside,regular⟩ := tokamak_regular_level_geometry ho hq.flux side.inside side.regular
  have sp := smoothAt_of_near hq.flux.smoothFlux hx.1
  have ck : ContDiff ℝ ∞ (K a o) := (crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)
  have dk : fderiv ℝ (K a o) x = crossCLM a :=
    ((crossCLM a).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const o)).fderiv
  have tk : (fieldJet (K a o) x).trace = 0 := by
    simp [fieldJet,Matrix.trace,Matrix.diag,dk,crossCLM,cross_apply,basisVec,Fin.sum_univ_three]
  have comm : bracket (B x) (K a o x) (fieldJet B x) (fieldJet (K a o) x) = 0 := by
    simpa [bracket,eval_fieldJet,QSR.RotationVariation.variation] using
      (front_trace ho he hq side x hx).1
  have zero : grad A x ×₃ grad ψ x = 0 := by
    unfold A
    rw [← curl_scale_gradient
      ((rotationFluxCoefficient_smooth he hq.flux hx.1 (regular x hx)).differentiableAt (by simp))
      (sp.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))),
      ← front_factor_jet ho he hq side x hx,fieldJet_cross
        ((smoothAt_of_near he.smoothB hx.1).differentiableAt (by simp))
        (ck.differentiable (by simp) _),curl_cross_identity,comm,tk,he.divZero x (inside hx)]
    simp
  obtain ⟨r,hr⟩ := parallel_of_cross_zero (regular x hx)
    (by rw [←cross_anticomm (grad A x) _,zero,neg_zero])
  change fderiv ℝ A x v = 0
  rw [←eval_grad,←hr,dotProduct_smul,hv,smul_zero]

theorem front_flux_constant : constant Ω ψ (rotationFluxCoefficient B ψ a o) w := by
  obtain ⟨_,inside,regular⟩ := tokamak_regular_level_geometry ho hq.flux side.inside side.regular
  have whole := @strongQS_scalar_constant_on_regular_level Ω B u p ψ
    (rotationFluxCoefficient B ψ a o) ho he hq w side.inside side.regular
  apply fun y hy => whole ?_ ?_ y hy.1 hy.2
  · intro y hy
    exact (rotationFluxCoefficient_smooth he hq.flux hy.1 (regular y hy)).differentiableAt (by simp)
  · intro y hy
    have h := @front_flux_tangent _ _ _ _ _ _ _ _ _ ho he hq side y hy
    exact ⟨h (hq.flux.fieldTangent y (inside hy)),h (by rw [←hq.crossEq y (inside hy),dot_cross_self])⟩

theorem front_pairing_ne_two (an : a ≠ 0)
    (h0 : constant Ω ψ (strength B) w) (h1 : constant Ω ψ (normalJet ψ (strength B) 1) w)
    (x : V) (hx : x ∈ level Ω ψ w) : B x ⬝ᵥ K a o x ≠ 0 := by
  intro hit
  obtain ⟨compact,inside,regular⟩ := tokamak_regular_level_geometry ho hq.flux side.inside side.regular
  obtain ⟨μ,_,pr⟩ := normal_front_two ho he hq side.inside side.regular h0 h1
  have I := front_pairing ho he hq side
  have tr := front_trace ho he hq side
  apply no_meridional_flux_first_jets (β:=rotationFluxCoefficient B ψ a o w)
    he hq.flux compact ⟨x,hx⟩ inside ?_ regular an (fun y hy => (tr y hy).2.1)
      (fun y hy => (tr y hy).1) (fun y hy => (I y hy).trans ((I x hx).symm.trans hit)) pr
  · intro y hy
    rw [rotationFluxCoefficient_factor (regular y hy) (hq.flux.fieldTangent y (inside hy))
      (tr y hy).2.1,front_flux_constant ho he hq side y hy]
  · intro y hy
    filter_upwards [ho.isOpen.mem_nhds (inside hy)] with z hz eq
    exact ⟨subset_closure hz,eq.trans hy.2⟩

theorem front_pairing_ne (an : a ≠ 0) (flat : flatH Ω B ψ w)
    (x : V) (hx : x ∈ level Ω ψ w) : B x ⬝ᵥ K a o x ≠ 0 :=
  front_pairing_ne_two ho he hq side an (flat 0) (flat 1) x hx

end QSR.DC
