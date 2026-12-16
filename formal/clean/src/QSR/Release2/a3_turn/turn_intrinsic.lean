import QSR.Release2.a3_turn.turn_transport
import QSR.TokamakMeridionalObstruction

/-! Normalized transverse determinant in the physical frame (N,e,u). -/
noncomputable section
namespace QSR.FrontCramer.Turn
open QSR.LocalJet QSR.Target QSR.FrontCramer QSR.FluxTransport QSR.RotationVariation QSR.VacuumRank
open QSR.TokamakMeridionalObstruction Set Filter Matrix
open scoped Topology ContDiff
open private generator_total from QSR.TransverseFlux
open private positive_strength total_smooth sqrtInverse from QSR.Release2.a3_divergence.physical_cramer
open private grad_smooth from QSR.RankNecessity

def offset (ψ : Scalar) (c : ℝ) (x : V) := ψ x-c
def value (B : Field) (f : Scalar) := act (eField B) f
def det (B : Field) (p ψ f : Scalar) (x : V) :=
  act (fluxNormal ψ) (totalPressure p B) x*act (eField B) (value B f) x -
    value B f x*act (fluxNormal ψ) (labelQ B p) x

private theorem act_smooth {X : Field} {F : Scalar} {x : V}
    (sx : ContDiffAt ℝ ∞ X x) (sf : ContDiffAt ℝ ∞ F x) : ContDiffAt ℝ ∞ (act X F) x :=
  (sf.fderiv_right (m:=∞) (by simp)).clm_apply sx

theorem frame_smooth {Ω : Set V} {B u : Field} {p ψ : Scalar} (he : Equilibrium Ω B p)
    (qs : StrongQS Ω B p ψ u) {x : V} (hx : x∈Ω) (reg : grad ψ x≠0) :
    ContDiffAt ℝ ∞ (eField B) x ∧ ContDiffAt ℝ ∞ (fluxNormal ψ) x := by
  have sb := smoothAt_of_near he.smoothB (subset_closure hx)
  have sp := positive_strength he hx
  have ss := (data_smooth sb).1.sqrt sp.ne'
  have sg := grad_smooth (smoothAt_of_near qs.flux.smoothFlux (subset_closure hx))
  refine ⟨(ss.inv (Real.sqrt_pos.mpr sp).ne').smul sb,?_⟩
  exact (((dotCLM.contDiff.contDiffAt.comp x sg).clm_apply sg).inv
    (dotProduct_self_eq_zero.not.mpr reg)).smul sg

theorem magnetic_flux_zero {Ω : Set V} {B : Field} {p ψ : Scalar} (flux : Flux Ω B p ψ)
    {x : V} (hx : x∈Ω) : act (eField B) ψ x=0 := by
  simp only [act,eField,map_smul,smul_eq_mul,←eval_grad,flux.fieldTangent x hx,mul_zero]

private theorem normal_one {ψ : Scalar} {x : V} (reg : grad ψ x≠0) :
    act (fluxNormal ψ) ψ x=1 := by
  rw [act,←eval_grad,fluxNormal,smul_dotProduct,smul_eq_mul,inv_mul_cancel₀ (dotProduct_self_eq_zero.not.mpr reg)]

private theorem factor_tangent {X : Field} {s f : Scalar} {H : ℝ→ℝ} {x : V} (j : ℕ)
    (ds : DifferentiableAt ℝ s x) (df : DifferentiableAt ℝ f x) (dh : DifferentiableAt ℝ H (s x))
    (tang : act X s x=0) :
    act X (fun z => H (s z)+(s z)^j*f z) x=(s x)^j*act X f x := by
  have hs := ds.hasFDerivAt
  have h := (dh.hasDerivAt.comp_hasFDerivAt x hs).add
    (((hasDerivAt_pow j (s x)).comp_hasFDerivAt x hs).mul df.hasFDerivAt)
  rw [act,show fderiv ℝ (fun z => H (s z)+(s z)^j*f z) x=_ from h.fderiv]
  change fderiv ℝ s x (X x)=0 at tang
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,tang,mul_zero,zero_add,add_zero]
  rfl

private theorem power_tangent {X : Field} {s f : Scalar} {x : V} (j : ℕ)
    (ds : DifferentiableAt ℝ s x) (df : DifferentiableAt ℝ f x) (tang : act X s x=0) :
    act X (fun z => (s z)^j*f z) x=(s x)^j*act X f x := by
  simpa only [zero_add] using factor_tangent (H:=fun _ => (0:ℝ)) j ds df (differentiableAt_const 0) tang

private theorem offset_tangent {X : Field} {ψ : Scalar} {x : V} (c : ℝ) (t : act X ψ x=0) :
    act X (offset ψ c) x=0 := by
  change fderiv ℝ (fun z => ψ z-c) x (X x)=0
  rwa [fderiv_sub_const]

/-- A regular scalar has no locally constant germ. Thus vanishing of s^j F
throughout the open collar forces F=0 even on its central level. -/
private theorem remove_power {s f : Scalar} {x : V} {j : ℕ} (reg : fderiv ℝ s x≠0)
    (cf : ContinuousAt f x) (zero : ∀ᶠ y in 𝓝 x,s y^j*f y=0) : f x=0 := by
  by_contra ne
  have near : s =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [zero,cf.eventually_ne ne] with y hy ny
    by_contra sy
    exact (mul_ne_zero (pow_ne_zero _ sy) ny) hy
  exact reg (by rw [near.fderiv_eq,fderiv_const];rfl)

private theorem shifted_regular {ψ : Scalar} {x : V} (reg : grad ψ x≠0) (c : ℝ) :
    fderiv ℝ (offset ψ c) x≠0 := by
  intro z
  change fderiv ℝ (fun y => ψ y-c) x=0 at z
  rw [fderiv_sub_const] at z
  exact reg (funext fun i => DFunLike.congr_fun z (basisVec i))

theorem commutes_unit {Ω : Set V} {B u : Field} {p ψ : Scalar} (ho : Domain Ω)
    (he : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {x : V} (hx : x∈Ω) : variation u (eField B) x=0 := by
  have sb := smoothAt_of_near he.smoothB (subset_closure hx)
  have hs := (sqrtInverse he hx).smul (sb.differentiableAt (by simp)).hasFDerivAt
  have vals := interior_identities ho he qs hx
  change fderiv ℝ (eField B) x (u x)-fderiv ℝ u x ((Real.sqrt (strength B x))⁻¹ • B x)=_
  rw [show fderiv ℝ (eField B) x=_ from hs.fderiv,map_smul]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,
    smul_eq_mul,show fderiv ℝ (strength B) x (u x)=0 from vals.2.2.1,mul_zero,zero_smul,zero_add,add_zero]
  rw [sub_eq_zero.mp vals.2.1,sub_self]

/-- The Taylor presentation is an actual identity on both sides of the
surface. Its quotient is conserved by the original generator, including on
the surface. The derivative e(f) is conserved there by the same generator. -/
theorem quotient_identities {Ω : Set V} {B u : Field} {p ψ f : Scalar} (ho : Domain Ω)
    (he : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {x : V} (hx : x∈Ω) (reg : grad ψ x≠0)
    (c : ℝ) (j : ℕ) (H : ℝ→ℝ) (sf : ∀ᶠ z in 𝓝 x,ContDiffAt ℝ ∞ f z)
    (sh : ∀ᶠ z in 𝓝 x,DifferentiableAt ℝ H (offset ψ c z))
    (present : totalPressure p B =ᶠ[𝓝 x] fun z => H (offset ψ c z)+(offset ψ c z)^j*f z) :
    labelQ B p =ᶠ[𝓝 x] (fun z => (offset ψ c z)^j*value B f z) ∧
    act u f =ᶠ[𝓝 x] (fun _ => 0) ∧ act u (value B f) =ᶠ[𝓝 x] (fun _ => 0) := by
  let s := offset ψ c
  have sg := grad_smooth (smoothAt_of_near qs.flux.smoothFlux (subset_closure hx))
  have collar := ho.isOpen.mem_nhds hx
  have pr (X : Field) (z : V) (iz : z∈Ω) (eqn : totalPressure p B =ᶠ[𝓝 z] fun w => H (s w)+(s w)^j*f w)
      (hz : DifferentiableAt ℝ H (s z)) (dz : ContDiffAt ℝ ∞ f z) (tan : act X ψ z=0) :
      act X (totalPressure p B) z=(s z)^j*act X f z := by
    change fderiv ℝ (totalPressure p B) z (X z)=_
    rw [eqn.fderiv_eq]
    exact factor_tangent j ((smoothAt_of_near qs.flux.smoothFlux (subset_closure iz)).differentiableAt (by simp)|>.sub_const c)
      (dz.differentiableAt (by simp)) hz (offset_tangent c tan)
  have q := by
    filter_upwards [collar,present.eventuallyEq_nhds,sh,sf] with z iz hz gs ds using
      pr (eField B) z iz hz gs ds (magnetic_flux_zero qs.flux iz)
  have raw : ∀ᶠ z in 𝓝 x,s z^j*act u f z=0 := by
    filter_upwards [collar,present.eventuallyEq_nhds,sh,sf] with z iz hz gs ds
    exact (pr u z iz hz gs ds (interior_identities ho he qs iz).1).symm.trans (generator_total ho he qs iz)
  have uf : act u f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [sg.continuousAt.eventually_ne reg,collar,sf,eventually_eventually_nhds.mpr raw] with z rz iz dz nz
    exact remove_power (shifted_regular rz c)
      (act_smooth (smoothAt_of_near qs.smoothU (subset_closure iz)) dz).continuousAt nz
  refine ⟨q,uf,?_⟩
  filter_upwards [collar,sg.continuousAt.eventually_ne reg,sf,uf.eventuallyEq_nhds] with z iz rz dz uz
  have cm := commutator ((smoothAt_of_near qs.smoothU (subset_closure iz)).differentiableAt (by simp))
    ((frame_smooth he qs iz rz).1.differentiableAt (by simp)) (dz.of_le (show (2:WithTop ℕ∞)≤∞ from WithTop.coe_le_coe.mpr le_top))
  change act u (act (eField B) f) z=0
  rw [cm,act,commutes_unit ho he qs iz,map_zero,zero_add,act,uz.fderiv_eq,fderiv_const]
  rfl

#print axioms frame_smooth
#print axioms magnetic_flux_zero
#print axioms commutes_unit
#print axioms quotient_identities
end QSR.FrontCramer.Turn
