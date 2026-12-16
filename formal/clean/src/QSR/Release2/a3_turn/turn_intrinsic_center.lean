import QSR.Release2.a3_turn.turn_intrinsic_coframe
import QSR.Release2.circle_front_linear.confined_orbit

/-! The exact two radial derivatives at the entire central level. -/
noncomputable section
namespace QSR.FrontCramer.Turn
open QSR.LocalJet QSR.Target QSR.FrontCramer QSR.FluxTransport QSR.RotationVariation
open QSR.TokamakMeridionalObstruction Set Filter
open scoped Topology ContDiff
open private total_smooth from QSR.Release2.a3_divergence.physical_cramer
open private normal_one act_smooth from QSR.Release2.a3_turn.turn_intrinsic

private theorem central_derivative {ψ f : Scalar} {x : V} (reg : grad ψ x≠0) (sp : DifferentiableAt ℝ ψ x)
    (df : DifferentiableAt ℝ f x) (c : ℝ) (center : ψ x=c) (n : ℕ) (H : ℝ→ℝ) (dh : DifferentiableAt ℝ H 0) :
    act (fluxNormal ψ) (fun z => H (offset ψ c z)+(offset ψ c z)^(n+1)*f z) x=
      deriv H 0+(if n=0 then f x else 0) := by
  let s := offset ψ c
  let N := fluxNormal ψ
  have ds : HasFDerivAt s (fderiv ℝ ψ x) x := sp.hasFDerivAt.sub_const c
  have sx : s x=0 := sub_eq_zero.mpr center
  have dx : fderiv ℝ ψ x (N x)=1 := normal_one reg
  have dh' : DifferentiableAt ℝ H (s x) := sx ▸ dh
  have h := (dh'.hasDerivAt.comp_hasFDerivAt x ds).add (((hasDerivAt_pow (n+1) (s x)).comp_hasFDerivAt x ds).mul df.hasFDerivAt)
  change fderiv ℝ (fun z => H (s z)+(s z)^(n+1)*f z) x (N x)=_
  rw [show fderiv ℝ (fun z => H (s z)+(s z)^(n+1)*f z) x=_ from h.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,sx,dx,mul_one,Nat.add_sub_cancel,
    zero_pow (Nat.succ_ne_zero n),zero_mul,zero_add]
  cases n <;> simp [sx]

theorem central_normals {Ω : Set V} {B u : Field} {p ψ f : Scalar} (ho : Domain Ω)
    (he : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {x : V} (hx : x∈Ω) (reg : grad ψ x≠0)
    (c : ℝ) (center : ψ x=c) (n : ℕ) (H : ℝ→ℝ) (sf : ∀ᶠ z in 𝓝 x,ContDiffAt ℝ ∞ f z)
    (sh : ∀ᶠ z in 𝓝 x,DifferentiableAt ℝ H (offset ψ c z))
    (present : totalPressure p B =ᶠ[𝓝 x] fun z => H (offset ψ c z)+(offset ψ c z)^(n+1)*f z) :
    act (fluxNormal ψ) (totalPressure p B) x=deriv H 0+(if n=0 then f x else 0) ∧
    act (fluxNormal ψ) (labelQ B p) x=(if n=0 then value B f x else 0) := by
  have dx := (smoothAt_of_near qs.flux.smoothFlux (subset_closure hx)).differentiableAt (by simp)
  have dz : offset ψ c x=0 := sub_eq_zero.mpr center
  have dh : DifferentiableAt ℝ H 0 := dz ▸ sh.self_of_nhds
  have q := (quotient_identities ho he qs hx reg c (n+1) H sf sh present).1
  have dv := (act_smooth (frame_smooth he qs hx reg).1 sf.self_of_nhds).differentiableAt (by simp)
  constructor
  · change fderiv ℝ (totalPressure p B) x (fluxNormal ψ x)=_
    rw [present.fderiv_eq]
    exact central_derivative reg dx (sf.self_of_nhds.differentiableAt (by simp)) c center n H dh
  · change fderiv ℝ (labelQ B p) x (fluxNormal ψ x)=_
    rw [q.fderiv_eq]
    have h := central_derivative reg dx dv c center n (fun _ => 0) (differentiableAt_const 0)
    simpa only [zero_add,deriv_const] using h

/-- A complete compact regular level of constant total pressure cannot have
its transverse first derivative vanishing everywhere. -/
theorem constant_level_normal_nonzero {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {y : V}
    (iy : y∈Ω) (ry : grad ψ y≠0) (t μ : ℝ)
    (flat : ∀ z∈{w∈closure Ω | ψ w=ψ y},totalPressure p B z=t)
    (normal : ∀ z∈{w∈closure Ω | ψ w=ψ y},act (fluxNormal ψ) (totalPressure p B) z=μ) : μ≠0 := by
  let S := {w∈closure Ω | ψ w=ψ y}
  obtain ⟨_,inside,reg⟩ := tokamak_regular_level_geometry ho qs.flux iy ry
  obtain ⟨F⟩ := QSR.CommutingFlows.strongQS_regular_surface_commuting_flows ho he qs iy ry
  let y₀ : S := ⟨y,subset_closure iy,rfl⟩
  let γ := fun t => (F.magnetic t y₀ : V)
  have gs (t : ℝ) : γ t∈S := (F.magnetic t y₀).2
  have d (t : ℝ) : HasDerivAt γ (B (γ t)) t := F.magnetic_ode y₀ t
  have vel : deriv γ=B ∘ γ := funext fun t => (d t).deriv
  have acc (t : ℝ) : HasDerivAt (deriv γ) (fderiv ℝ B (γ t) (B (γ t))) t := by
    rw [vel]
    exact ((smoothAt_of_near he.smoothB (gs t).1).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (d t)
  obtain ⟨k,bend⟩ := QSR.InteriorMagneticTime.confined_orbit_bends ho he (fun t => (gs t).1) d
    (fun t => (acc t).differentiableAt)
  let z := γ k
  have hz : z∈S := gs k
  have sp := smoothAt_of_near qs.flux.smoothFlux hz.1
  have st := (total_smooth he (inside hz)).differentiableAt (by simp)
  have face : ∀ᶠ w in 𝓝 z,ψ w=ψ z → totalPressure p B w=t := by
    filter_upwards [ho.isOpen.mem_nhds (inside hz)] with w hw equal
    exact flat w ⟨subset_closure hw,equal.trans hz.2⟩
  have g := regular_face_first_jet sp (reg z hz) st face (normal z hz)
  intro zero
  rw [zero,zero_smul,equilibrium_total_pressure_acceleration he (inside hz)] at g
  have az := (smul_eq_zero.mp g).resolve_left (by norm_num)
  apply bend
  rw [(acc k).deriv,az]
  simp

/-- With j=n+2 the spatial total-pressure gradient is forced to have a
nonzero normal coefficient on the entire compact regular flux surface. -/
theorem higher_slope_nonzero {Ω : Set V} {B u : Field} {p ψ f : Scalar} (ho : Domain Ω)
    (he : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {y : V} (iy : y∈Ω) (ry : grad ψ y≠0)
    (n : ℕ) (H : ℝ→ℝ)
    (smoothF : ∀ x∈{z∈closure Ω | ψ z=ψ y},∀ᶠ z in 𝓝 x,ContDiffAt ℝ ∞ f z)
    (smoothH : ∀ x∈{z∈closure Ω | ψ z=ψ y},∀ᶠ z in 𝓝 x,DifferentiableAt ℝ H (offset ψ (ψ y) z))
    (presentation : ∀ x∈{z∈closure Ω | ψ z=ψ y},totalPressure p B =ᶠ[𝓝 x] fun z =>
      H (offset ψ (ψ y) z)+(offset ψ (ψ y) z)^(n+2)*f z) : deriv H 0≠0 := by
  obtain ⟨_,inside,reg⟩ := tokamak_regular_level_geometry ho qs.flux iy ry
  apply constant_level_normal_nonzero ho he qs iy ry (H 0) (deriv H 0)
  · intro x hx
    have p := (presentation x hx).self_of_nhds
    simpa only [offset,hx.2,sub_self,zero_pow (Nat.succ_ne_zero (n+1)),zero_mul,add_zero] using p
  · intro x hx
    have nh := (central_normals ho he qs (inside hx) (reg x hx) (ψ y) hx.2 (n+1) H
      (smoothF x hx) (smoothH x hx) (presentation x hx)).1
    simpa using nh

#print axioms central_normals
#print axioms constant_level_normal_nonzero
#print axioms higher_slope_nonzero
end QSR.FrontCramer.Turn
