import QSR.Release2.a3_turn.turn_intrinsic_center
import QSR.Release2.a3_turn.turn_surface_crossing
import QSR.Release2.a3.inner_band
import QSR.Release2.a3_turn.finite_crossing

/-! A single two-sided isodynamic patch through a point of a flat stopping
surface forces symmetry across the entire surface. Only its order zero and
order one strength traces enter the proof. -/
noncomputable section
namespace QSR.FrontCramer.Turn
open QSR.LocalJet QSR.Target QSR.FrontCramer QSR.Rotation QSR.FluxTransport QSR.RotationVariation
open QSR.VacuumRank QSR.GradedFront QSR.TokamakMeridionalObstruction Set Filter
open scoped Topology ContDiff
open private total_smooth from QSR.Release2.a3_divergence.physical_cramer
open private normal_one act_smooth from QSR.Release2.a3_turn.turn_intrinsic
open private grad_smooth from QSR.RankNecessity
open private generator_total from QSR.TransverseFlux

/-- The profile is quantified as a plain function; all its regularity needed
in the argument follows from regularity of the physical flux coordinate. -/
def HasStrengthProfilePatch (Ω : Set V) (B : Field) (ψ : Scalar) (w : V) : Prop :=
  ∃ x∈level Ω ψ w,∃ H : ℝ→ℝ,strength B =ᶠ[𝓝 x] H ∘ ψ

private theorem norm_total {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {x : V}
    (ix : x∈Ω) (reg : grad ψ x≠0) {P : ℝ→ℝ} (pr : ∀ z∈closure Ω,p z=P (ψ z)) :
    act (fluxNormal ψ) (totalPressure p B) x=2*deriv P (ψ x)+act (fluxNormal ψ) (strength B) x := by
  have nz : fderiv ℝ ψ x≠0 := fun h => reg (funext fun i => DFunLike.congr_fun h (basisVec i))
  have dp := (regular_pressure_profile dom eq qs.flux ix pr nz).2
  have sp := (smoothAt_of_near eq.smoothP (subset_closure ix)).differentiableAt (by simp)
  have sh := (data_smooth (smoothAt_of_near eq.smoothB (subset_closure ix))).1.differentiableAt (by simp)
  change fderiv ℝ (fun z => 2*p z+strength B z) x (fluxNormal ψ x)=_
  rw [fderiv_add (sp.const_mul 2) sh,fderiv_const_mul sp,dp]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    show fderiv ℝ ψ x (fluxNormal ψ x)=1 from normal_one reg,mul_one]
  rfl

theorem normal_total_nonzero {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {w : V} (iw : w∈Ω)
    (reg : grad ψ w≠0) (h0 : constant Ω ψ (strength B) w)
    (h1 : constant Ω ψ (normalJet ψ (strength B) 1) w) :
    ∀ x∈level Ω ψ w,act (fluxNormal ψ) (totalPressure p B) x≠0 := by
  obtain ⟨P,pr⟩ := qs.flux.pressureProfile
  obtain ⟨_,inside,rs⟩ := tokamak_regular_level_geometry dom qs.flux iw reg
  let μ := 2*deriv P (ψ w)+act (fluxNormal ψ) (strength B) w
  have nr (x : V) (hx : x∈level Ω ψ w) : act (fluxNormal ψ) (totalPressure p B) x=μ := by
    rw [norm_total dom eq qs (inside hx) (rs x hx) pr,hx.2]
    exact congrArg (_ + ·) (h1 x hx)
  have nn := constant_level_normal_nonzero dom eq qs iw reg (2*P (ψ w)+strength B w) μ
    (fun x hx => by change 2* p x+strength B x=_;rw [pr x hx.1,hx.2,h0 x hx]) nr
  exact fun x hx => (nr x hx) ▸ nn

theorem zero_coefficient_of_magnetic_patch {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {x : V}
    (ix : x∈Ω) (reg : grad ψ x≠0) (nz : act (fluxNormal ψ) (totalPressure p B) x≠0)
    (patch : ∀ᶠ z in 𝓝 x,alongB B z=0) :
    CoefficientGerm B p ψ (act (fluxNormal ψ) (totalPressure p B) x)⁻¹ 0 x := by
  let T := totalPressure p B
  let N := fluxNormal ψ
  let h := act N T
  have hn (z : V) (iz : z∈Ω) (rz : grad ψ z≠0) : ContDiffAt ℝ ∞ h z :=
    act_smooth (frame_smooth eq qs iz rz).2 (total_smooth eq iz)
  have r := (grad_smooth (smoothAt_of_near qs.flux.smoothFlux (subset_closure ix))).continuousAt.eventually_ne reg
  have nz' := (hn x ix reg).continuousAt.eventually_ne nz
  refine ⟨fun z => (h z)⁻¹,fun _ => 0,rfl,rfl,?_⟩
  filter_upwards [dom.isOpen.mem_nhds ix,r,nz',patch] with z iz rz nn van
  refine ⟨(hn z iz rz).inv nn,contDiffAt_const,?_⟩
  apply frame_ext eq qs iz rz
  · change act N ψ z=(h z)⁻¹*h z+0*_
    rw [normal_one rz,inv_mul_cancel₀ nn,zero_mul,add_zero]
  · have hz : act (eField B) T z=0 := (labelQ_eq eq iz).trans (by rw [van,mul_zero])
    change act (eField B) ψ z=(h z)⁻¹*act (eField B) T z+0*_
    rw [magnetic_flux_zero qs.flux iz,hz,mul_zero,zero_mul,zero_add]
  · have hz : act u T z=0 := generator_total dom eq qs iz
    change act u ψ z=(h z)⁻¹*act u T z+0*_
    rw [show act u ψ z=0 from (interior_identities dom eq qs iz).1,hz,mul_zero,zero_mul,zero_add]

theorem magnetic_patch_of_profile {Ω : Set V} {B : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (flux : Flux Ω B p ψ) {x : V}
    (ix : x∈Ω) (reg : grad ψ x≠0) {H : ℝ→ℝ} (patch : strength B =ᶠ[𝓝 x] H ∘ ψ) :
    ∀ᶠ z in 𝓝 x,alongB B z=0 := by
  have r := (grad_smooth (smoothAt_of_near flux.smoothFlux (subset_closure ix))).continuousAt.eventually_ne reg
  filter_upwards [dom.isOpen.mem_nhds ix,r,patch.eventuallyEq_nhds] with z iz rz hz
  have sp := smoothAt_of_near flux.smoothFlux (subset_closure iz)
  have sh := (data_smooth (smoothAt_of_near eq.smoothB (subset_closure iz))).1
  have nz : fderiv ℝ ψ z≠0 := fun v => rz (funext fun i => DFunLike.congr_fun v (basisVec i))
  have dh := QSR.RegularProfile.fderiv_of_factor (by simp) sh sp nz hz
  change fderiv ℝ (strength B) z (B z)=0
  rw [dh,ContinuousLinearMap.smul_apply,smul_eq_mul,←eval_grad,flux.fieldTangent z iz,mul_zero]

theorem first_jet_level_with_magnetic_patch_crosses {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {α : ℝ} {a o w : V} (side : LowerSide Ω B ψ a o α w)
    (h0 : constant Ω ψ (strength B) w) (h1 : constant Ω ψ (normalJet ψ (strength B) 1) w)
    {x : V} (hx : x∈level Ω ψ w) (patch : ∀ᶠ z in 𝓝 x,alongB B z=0) :
    ∀ y∈level Ω ψ w,symmetrySet B ψ a o∈𝓝 y := by
  obtain ⟨_,inside,reg⟩ := tokamak_regular_level_geometry dom qs.flux side.inside side.regular
  have nz := normal_total_nonzero dom eq qs side.inside side.regular h0 h1 x hx
  have mark := zero_coefficient_of_magnetic_patch dom eq qs (inside hx) (reg x hx) nz patch
  obtain ⟨σ,sign,known⟩ := lower_orientation dom qs.flux side
  have all := whole_level_from_small_coefficients dom eq qs side.inside side.regular a o sign
    (fun ε ep => ⟨x,hx,_,0,by simpa only [abs_zero] using ep,mark⟩) known
  exact fun _ hy => all _ hy.1 hy.2

/-- A single arbitrary bilateral strength profile on a flat level gives actual
symmetry on a full ambient neighborhood of every point of that level. -/
theorem flat_level_with_patch_crosses {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {α : ℝ} {a o w : V} (side : LowerSide Ω B ψ a o α w)
    (flat : flatH Ω B ψ w) (patch : HasStrengthProfilePatch Ω B ψ w) :
    ∀ y∈level Ω ψ w,symmetrySet B ψ a o∈𝓝 y := by
  obtain ⟨x,hx,H,h⟩ := patch
  obtain ⟨_,ins,r⟩ := tokamak_regular_level_geometry dom qs.flux side.inside side.regular
  exact first_jet_level_with_magnetic_patch_crosses dom eq qs side (flat 0) (flat 1) hx
    (magnetic_patch_of_profile dom eq qs.flux (ins hx) (r x hx) h)

theorem flat_with_profile_crosses {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) (a o : V) :
    Crosses Ω B ψ a o (fun w => flatH Ω B ψ w ∧ HasStrengthProfilePatch Ω B ψ w) :=
  fun _ w s h => flat_level_with_patch_crosses dom eq qs s h.1 h.2 w ⟨subset_closure s.inside,rfl⟩

/-- A failure forces variation of the strength along the magnetic field
arbitrarily close to every single point of the surface. -/
theorem noncrossing_requires_magnetic_variation {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {α : ℝ} {a o w : V} (side : LowerSide Ω B ψ a o α w)
    (h0 : constant Ω ψ (strength B) w) (h1 : constant Ω ψ (normalJet ψ (strength B) 1) w)
    (failure : ∃ y∈level Ω ψ w,symmetrySet B ψ a o∉𝓝 y) :
    ∀ x∈level Ω ψ w,∃ᶠ z in 𝓝 x,alongB B z≠0 := by
  obtain ⟨y,hy,no⟩ := failure
  intro x hx
  change ¬∀ᶠ z in 𝓝 x,¬alongB B z≠0
  simpa using fun h => no (first_jet_level_with_magnetic_patch_crosses dom eq qs side h0 h1 hx h y hy)

private theorem tangent_vanishes_on_constant_level {Ω : Set V} {B : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (flux : Flux Ω B p ψ) {w : V}
    (hh : constant Ω ψ (strength B) w) {x : V} (ix : x∈Ω) (rx : grad ψ x≠0) (xw : ψ x=ψ w) :
    alongB B x=0 := by
  have sp := smoothAt_of_near flux.smoothFlux (subset_closure ix)
  have sh := (data_smooth (smoothAt_of_near eq.smoothB (subset_closure ix))).1
  have face : ∀ᶠ y in 𝓝 x,ψ y=ψ x → strength B y=strength B w := by
    filter_upwards [dom.isOpen.mem_nhds ix] with y iy xy using hh y ⟨subset_closure iy,xy.trans xw⟩
  have g := regular_face_first_jet sp rx (sh.differentiableAt (by simp)) face rfl
  change fderiv ℝ (strength B) x (B x)=0
  rw [←eval_grad,g,dotProduct_smul,smul_eq_mul,flux.fieldTangent x ix,mul_zero]

/-- On the finite-pairing, flat-strength branch the old inner-band theorem
locates every required violation on the strictly unknown side. -/
theorem finite_pairing_failure_requires_outer_variation {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {α : ℝ} {a o w : V} (az : a≠0) (side : LowerSide Ω B ψ a o α w)
    (finite : finiteC Ω B u ψ w) (h0 : constant Ω ψ (strength B) w)
    (h1 : constant Ω ψ (normalJet ψ (strength B) 1) w)
    (failure : ∃ y∈level Ω ψ w,symmetrySet B ψ a o∉𝓝 y) :
    ∀ x∈level Ω ψ w,∃ᶠ z in 𝓝 x,z∈Ω ∧ |ψ w-α| < |ψ z-α| ∧ alongB B z≠0 := by
  obtain ⟨j,jp,lower,_⟩ := finite
  obtain ⟨δ,dp,band⟩ := zero_pairing_inner_isodynamic_band dom eq qs az side (lower 0 jp) h0 h1
  obtain ⟨_,inside,regular⟩ := tokamak_regular_level_geometry dom qs.flux side.inside side.regular
  intro x hx
  have varying := noncrossing_requires_magnetic_variation dom eq qs side h0 h1 failure x hx
  have sf := smoothAt_of_near qs.flux.smoothFlux hx.1
  have sc : ContinuousAt (fun z => |ψ z-ψ w|) x := (sf.continuousAt.sub continuousAt_const).abs
  have near : ∀ᶠ z in 𝓝 x, |ψ z-ψ w| < min δ (|ψ w-α|) := by
    apply sc.eventually_lt continuousAt_const
    simpa only [hx.2,sub_self,abs_zero] using lt_min dp side.away
  have rz := (grad_smooth sf).continuousAt.eventually_ne (regular x hx)
  obtain ⟨σ,sg,_,orient⟩ := QSR.FrontCoordinates.ActualChart.oriented_levels side.away
  apply varying.mp
  filter_upwards [dom.isOpen.mem_nhds (inside hx),rz,near] with z iz reg d nz
  refine ⟨iz,?_,nz⟩
  by_contra hn
  have le := le_of_not_gt hn
  rcases lt_or_eq_of_le le with hlo|equal
  · obtain ⟨w',_,lv,_,const⟩ := band (ψ z) (lt_min_iff.mp d).1 hlo
    exact nz (tangent_vanishes_on_constant_level dom eq qs.flux const iz reg lv.symm)
  · have dist := orient (ψ z-ψ w) (lt_min_iff.mp d).2
    rw [show ψ w+(ψ z-ψ w)=ψ z by ring,equal,sub_self] at dist
    have zn : σ≠0 := by rcases sg with s|s <;> simp [s]
    have levelEq := sub_eq_zero.mp ((mul_eq_zero.mp dist.symm).resolve_left zn)
    exact nz (tangent_vanishes_on_constant_level dom eq qs.flux h0 iz reg levelEq)

#print axioms finite_pairing_failure_requires_outer_variation
#print axioms normal_total_nonzero
#print axioms zero_coefficient_of_magnetic_patch
#print axioms magnetic_patch_of_profile
#print axioms first_jet_level_with_magnetic_patch_crosses
#print axioms flat_level_with_patch_crosses
#print axioms flat_with_profile_crosses
#print axioms noncrossing_requires_magnetic_variation
end QSR.FrontCramer.Turn
