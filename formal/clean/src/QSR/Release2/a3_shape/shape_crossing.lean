import QSR.Release2.a3_shape.shape_marks

/-! Crossing an all-orders constant-strength surface with an actual smooth
normalized angular profile. The radial amplitude can vanish identically on
the known side, or vanish faster than every power at the front. -/
noncomputable section
namespace QSR.FrontCramer
open QSR.LocalJet QSR.Target QSR.FluxTransport QSR.RotationVariation QSR.GradedFront QSR.VacuumRank
open QSR.TokamakMeridionalObstruction QSR.FrontCramer.Turn Set Filter
open scoped Topology ContDiff
open private amplitude_tangent from QSR.Release2.a3_shape.shape_coframe
open private act_smooth from QSR.Release2.a3_turn.turn_intrinsic
open private generator_total from QSR.TransverseFlux
open private positive_strength from QSR.Release2.a3_divergence.physical_cramer
open private flux_map from QSR.Release2.a3.inner_band_jets

def HasAngularProfile (Ω : Set V) (B : Field) (p ψ : Scalar) (w : V) : Prop :=
  ∃ (H η : ℝ→ℝ) (f : Scalar), Differentiable ℝ H ∧ Differentiable ℝ η ∧
    (∀ x∈level Ω ψ w,(∀ᶠ z in 𝓝 x,ContDiffAt ℝ ∞ f z) ∧
      totalPressure p B =ᶠ[𝓝 x] fun z => H (ψ z)+η (ψ z)*f z) ∧
    ∃ x∈level Ω ψ w, ∃ y∈level Ω ψ w, f x≠f y

theorem angular_profile_crosses_level {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {α : ℝ} {a o w : V} (side : LowerSide Ω B ψ a o α w)
    (h0 : constant Ω ψ (strength B) w) (h1 : constant Ω ψ (normalJet ψ (strength B) 1) w)
    (profile : HasAngularProfile Ω B p ψ w) :
    ∀ x∈level Ω ψ w,symmetrySet B ψ a o∈𝓝 x := by
  obtain ⟨H,η,f,dH,dη,data,different⟩ := profile
  obtain ⟨_,inside,rs⟩ := tokamak_regular_level_geometry dom qs.flux side.inside side.regular
  have tangential (x : V) (hx : x∈level Ω ψ w) (X : Field)
      (tang : ∀ z∈Ω,act X ψ z=0) :
      ∀ᶠ z in 𝓝 x,act X (totalPressure p B) z=η (ψ z)*act X f z := by
    filter_upwards [dom.isOpen.mem_nhds (inside hx),(data x hx).1,(data x hx).2.eventuallyEq_nhds] with z iz fz germ
    change fderiv ℝ (totalPressure p B) z (X z)=_
    rw [germ.fderiv_eq]
    exact amplitude_tangent H η ((smoothAt_of_near qs.flux.smoothFlux (subset_closure iz)).differentiableAt (by simp))
      (fz.differentiableAt (by simp)) (dH _) (dη _) (tang z iz)
  have qeq (x : V) (hx : x∈level Ω ψ w) : labelQ B p =ᶠ[𝓝 x] fun z => η (ψ z)*value B f z :=
    tangential x hx (eField B) (fun _ iz => magnetic_flux_zero qs.flux iz)
  have wx : w∈level Ω ψ w := ⟨subset_closure side.inside,rfl⟩
  by_cases silent : ∀ᶠ t in 𝓝 (ψ w), η t=0
  · have pull := (smoothAt_of_near qs.flux.smoothFlux wx.1).continuousAt.tendsto.eventually silent
    have quiet : ∀ᶠ z in 𝓝 w,alongB B z=0 := by
      filter_upwards [pull,qeq w wx,dom.isOpen.mem_nhds side.inside] with z vanish q iz
      have eqn := labelQ_eq eq iz
      rw [q,vanish,zero_mul] at eqn
      exact (mul_eq_zero.mp eqn.symm).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr (positive_strength eq iz)).ne')
    exact first_jet_level_with_magnetic_patch_crosses dom eq qs side h0 h1 wx quiet
  · have uf (x : V) (hx : x∈level Ω ψ w) : act u f x=0 := by
      by_contra ne
      have cont := (act_smooth (smoothAt_of_near qs.smoothU hx.1) (data x hx).1.self_of_nhds).continuousAt
      have vanish : ∀ᶠ z in 𝓝 x,η (ψ z)=0 := by
        filter_upwards [cont.eventually_ne ne,tangential x hx u (fun z iz => (interior_identities dom eq qs iz).1),
          dom.isOpen.mem_nhds (inside hx)] with z nz h iz
        exact (mul_eq_zero.mp (h.symm.trans (generator_total dom eq qs iz))).resolve_right nz
      have mp : map ψ (𝓝 x)=𝓝 (ψ x) := by
        simpa using flux_map (smoothAt_of_near qs.flux.smoothFlux hx.1) (rs x hx) univ
      apply silent
      rw [←hx.2,←mp]
      exact vanish
    have marks := amplitude_marks dom eq qs side.inside side.regular η dη h0 h1
      (fun x hx => (data x hx).1) qeq uf different
    obtain ⟨σ,sg,known⟩ := lower_orientation dom qs.flux side
    have all := whole_level_from_small_coefficients dom eq qs side.inside side.regular a o sg marks known
    exact fun x hx => all x hx.1 hx.2

#print axioms angular_profile_crosses_level
end QSR.FrontCramer
