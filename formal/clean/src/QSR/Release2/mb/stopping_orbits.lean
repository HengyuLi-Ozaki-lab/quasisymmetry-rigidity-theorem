import QSR.Release2.mb.level_surface
import QSR.Release2.mb.magnetic_flow
import QSR.Release2.ma.t2_regular_crossing
import Mathlib.Topology.LocallyConstant.Basic

noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport Set Filter Matrix
open scoped Topology ContDiff

/-- On the *whole* compact regular level the original generator pairing has
one value. The local smooth profiles need not have been chosen consistently. -/
theorem strongQS_regular_level_pairing {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {z : V} (inside : z∈Ω) (regular : grad ψ z≠0) :
    ∀ x∈closure Ω, ψ x=ψ z → B x ⬝ᵥ u x=B z ⬝ᵥ u z := by
  let S := {x∈closure Ω | ψ x=ψ z}
  have sz : z∈S := ⟨subset_closure inside,rfl⟩
  obtain ⟨a,b,_,ends⟩ := tokamak_flux_endpoints ho hq.flux
  have zends := ends z sz.1
  have region (x : S) : (x:V)∈Ω ∧ grad ψ x≠0 := by
    have ex := ends x x.property.1
    have eqn := x.property.2
    constructor
    · by_contra miss
      have fr : (x:V)∈frontier Ω := ⟨x.property.1,by simpa only [ho.isOpen.interior_eq] using miss⟩
      have zb := zends.2.1.mp (eqn ▸ ex.2.1.mpr fr)
      exact zb.2 (ho.isOpen.interior_eq.symm ▸ inside)
    · exact fun h => regular (zends.1.mp (eqn ▸ ex.1.mpr h))
  haveI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp
    (strongQS_regular_flux_surface_pathConnected ho he hq inside regular).isConnected.isPreconnected
  let f : S → ℝ := fun x => tokamakGeneratorDot B u x
  obtain ⟨_,_,profiles⟩ := strongQS_regular_interface_profiles ho he hq
  have hc : IsLocallyConstant f := by
    apply ((IsLocallyConstant.tfae f).out 0 1).mpr
    intro x
    obtain ⟨C,loc⟩ := profiles x (region x).1 (region x).2
    have here := loc.self_of_nhds.generator
    filter_upwards [continuous_subtype_val.continuousAt.eventually loc] with y hy
    exact hy.generator.trans ((congrArg C (y.property.2.trans x.property.2.symm)).trans here.symm)
  intro w hw level
  have eq := IsLocallyConstant.iff_is_const.mp hc ⟨w,hw,level⟩ ⟨z,sz⟩
  simpa only [f,tokamakGeneratorDot,dotProduct_comm (u w),dotProduct_comm (u z)] using eq

/-- Under (N), if symmetry fails there is a point on a compact regular
interior level such that every signed magnetic arc from it in that level
has zero field-strength derivative throughout. The same level contains a
point with nonzero derivative and the generator pairing never vanishes. -/
theorem strongQS_stopping_magnetic_arcs_of_N {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {a c : V} {R₂ : ℝ} (axis : a≠0) (rp : 0<R₂)
    (circle : ∀ y : V, (y∈closure Ω ∧ grad ψ y=0) ↔ a ⬝ᵥ (y-c)=0 ∧ (y-c) ⬝ᵥ (y-c)=R₂)
    (condition : NondegenerateFluxSurfaces Ω B u ψ)
    (fail : ∃ y∈closure Ω, variation (K a c) B y≠0 ∨ act (K a c) ψ y≠0) :
    let G := {x : V | variation (K a c) B x=0 ∧ act (K a c) ψ x=0}
    ∃ w z : V, let S := {x∈closure Ω | ψ x=ψ w}
      w∈S ∧ z∈S ∧ IsCompact S ∧ IsPathConnected S ∧ G∉𝓝 w ∧ G∈𝓝 z ∧
      alongB B z≠0 ∧ (∀ x∈S, B x ⬝ᵥ u x≠0) ∧
      ∀ (γ : ℝ → V) (a' b' m : ℝ), a'≤b' → γ a'=w → MapsTo γ (Icc a' b') S →
        (∀ t∈Icc a' b', HasDerivAt γ (m • B (γ t)) t) →
        ∀ t∈Icc a' b', G∉𝓝 (γ t) ∧ alongB B (γ t)=0 ∧ strength B (γ t)=strength B w := by
  classical
  intro G
  obtain ⟨α,w,z,hw,hz,_,compact,ins,reg,off,lower,bad,_,good,prod⟩ :=
    strongQS_first_front_mixed_points_of_N ho he hq axis rp circle condition fail
  let S := {x∈closure Ω | ψ x=ψ w}
  have pairing (x : V) (hx : x∈S) := strongQS_regular_level_pairing ho he hq (ins hw)
    (reg w hw) x hx.1 hx.2
  have nonzero (x : V) (hx : x∈S) : B x ⬝ᵥ u x≠0 := by
    rw [pairing x hx,←pairing z hz]
    exact left_ne_zero_of_mul prod
  refine ⟨w,z,hw,hz,compact,strongQS_regular_flux_surface_pathConnected ho he hq (ins hw) (reg w hw),
    bad,good,right_ne_zero_of_mul prod,nonzero,?_⟩
  intro γ l r m _ start path ode
  have zero (t : ℝ) (ht : t∈Icc l r) : G∉𝓝 (γ t) ∧ alongB B (γ t)=0 := by
    have lo : Icc l t ⊆ Icc l r := Icc_subset_Icc_right ht.2
    have stop : G∉𝓝 (γ t) := fun h => bad (start ▸ strongQS_magnetic_arc_zero_germ ho he hq a c ht.1
      (fun q hq' => (ode q (lo hq')).continuousAt.continuousWithinAt)
      (fun q hq' => ⟨ins (path (lo hq')),reg _ (path (lo hq'))⟩)
      (fun q hq' => ode q (lo (Ico_subset_Icc_self hq'))) h)
    refine ⟨stop,?_⟩
    by_contra nz
    have eq := (path ht).2
    exact stop (strongQS_transverse_regular_crossing ho he hq a c (α:=α) (ins (path ht))
      (reg _ (path ht)) (eq.symm ▸ off) (fun y hy h => lower y hy (by simpa only [eq] using h))
      (mul_ne_zero (nonzero _ (path ht)) nz))
  intro t ht
  refine ⟨(zero t ht).1,(zero t ht).2,?_⟩
  have d (q : ℝ) (hq' : q∈Icc l r) : HasDerivAt (fun s => strength B (γ s)) 0 q := by
    have smooth := smoothAt_of_near he.smoothB (subset_closure (ins (path hq')))
    have diff : DifferentiableAt ℝ (strength B) (γ q) :=
      ((dotCLM.contDiff.contDiffAt.comp _ smooth).clm_apply smooth).differentiableAt (by simp)
    have derivative := diff.hasFDerivAt.comp_hasDerivAt q (ode q hq')
    have eq : fderiv ℝ (strength B) (γ q) (B (γ q))=0 := (zero q hq').2
    simpa only [map_smul,eq,smul_zero] using derivative
  have bound := (convex_Icc l r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun s => strength B (γ s)) (f':=fun _ => 0) (fun s hs => (d s hs).hasDerivWithinAt)
    (C:=0) (fun _ _ => by simp) (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  simpa [start,←dist_eq_norm] using bound

#print axioms strongQS_regular_level_pairing
#print axioms strongQS_stopping_magnetic_arcs_of_N
end QSR.Target
