import QSR.Release2.mb.regular_surface
import QSR.Release2.mb.stopping_orbits

/-! The only two remaining whole-level alternatives for a smooth circular
input whose canonical rotation fails somewhere on the closed domain. -/
noncomputable section
set_option autoImplicit false
namespace QSR.Target
open QSR.LocalJet QSR.FluxTransport QSR.Rotation QSR.RotationVariation
open QSR.MagneticOrbit QSR.CommutingFlows QSR.VacuumRank Set Filter Matrix
open scoped Topology ContDiff

/-- If the first magnetic derivative of the strength vanishes throughout one
regular flux level, the strength itself has one value on the entire level. -/
theorem strongQS_field_strength_constant_on_regular_level {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {z : V} (iz : z∈Ω) (rz : grad ψ z≠0)
    (zero : ∀ y∈closure Ω, ψ y=ψ z → alongB B y=0) :
    ∀ y∈closure Ω, ψ y=ψ z → strength B y=strength B z := by
  let S := {x∈closure Ω | ψ x=ψ z}
  have hz : z∈S := ⟨subset_closure iz,rfl⟩
  obtain ⟨compact,inside,regular⟩ := tokamak_regular_level_geometry ho hq.flux iz rz
  obtain ⟨flows⟩ := strongQS_regular_surface_commuting_flows ho he hq iz rz
  let F (v : ℝ×ℝ) (a : S) := flows.magnetic v.1 (flows.generator v.2 a)
  have one (a : S) : F 0 a=a := by simp [F,flows.magnetic_zero,flows.generator_zero]
  have plus (s t : ℝ×ℝ) (a : S) : F (s+t) a=F s (F t a) := by
    simp only [F,Prod.fst_add,Prod.snd_add,flows.magnetic_add,flows.generator_add]
    rw [flows.commute t.1 s.2]
  have mag (a : S) (s t : ℝ) : HasDerivAt (fun r => (F (r,t) a : V)) (B (F (s,t) a)) s :=
    flows.magnetic_ode (flows.generator t a) s
  have gen (a : S) (s t : ℝ) : HasDerivAt (fun r => (F (s,r) a : V)) (u (F (s,t) a)) t := by
    simpa only [F,flows.commute] using flows.generator_ode (flows.magnetic s a) t
  have cb (y : V) (m : y∈S) := (smoothAt_of_near he.smoothB (subset_closure (inside m))).continuousAt
  have cu (y : V) (m : y∈S) := (smoothAt_of_near hq.smoothU (subset_closure (inside m))).continuousAt
  obtain ⟨b₀,hb⟩ := compact.exists_bound_of_continuousOn (fun y m => (cb y m).continuousWithinAt)
  obtain ⟨u₀,hu⟩ := compact.exists_bound_of_continuousOn (fun y m => (cu y m).continuousWithinAt)
  let M := max 0 (max b₀ u₀)
  have vel (a : S) := physical_orbit_velocity (f:=fun v => (F v a : V)) (a:V) (congrArg Subtype.val (one a))
    (mag a) (gen a) (cb _ a.2) (cu _ a.2) M (le_max_left ..) (fun v =>
      ⟨(hb _ (F v a).2).trans ((le_max_left ..).trans (le_max_right ..)),
       (hu _ (F v a).2).trans ((le_max_right ..).trans (le_max_right ..))⟩)
  have constant {X : Field} {γ : ℝ → S} (ode : ∀ t, HasDerivAt (fun s => (γ s : V)) (X (γ t)) t)
      (van : ∀ y : S, fderiv ℝ (strength B) (y:V) (X y)=0) (s : ℝ) : strength B (γ s)=strength B (γ 0) := by
    have der (t : ℝ) : HasDerivAt (fun r => strength B (γ r)) 0 t := by
      have sm := (data_smooth (smoothAt_of_near he.smoothB (γ t).2.1)).1
      exact van (γ t) ▸ (sm.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f:=fun r : ℝ => (γ r : V)) t (ode t)
    have bound := (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f':=fun _ => 0) (fun t _ => (der t).hasDerivWithinAt) (C:=0) (fun _ _ => by simp)
      (mem_univ (0:ℝ)) (mem_univ s)
    simpa [←dist_eq_norm] using bound
  intro y hy yl
  let mark : S := ⟨z,hz⟩
  obtain ⟨⟨s,t⟩,hit⟩ := strongQS_orbit_transitive hq inside regular (fun _ m _ n => m.2.trans n.2.symm)
    (strongQS_regular_flux_surface_pathConnected ho he hq iz rz).isConnected.isPreconnected F one plus vel mark ⟨y,hy,yl⟩
  have d1 := constant (γ:=fun r => flows.generator r mark) (flows.generator_ode mark)
    (fun x => (interior_identities ho he hq (inside x.2)).2.2.1) t
  have d2 := constant (γ:=fun r => flows.magnetic r (flows.generator t mark)) (flows.magnetic_ode _)
    (fun x => zero _ x.2.1 x.2.2) s
  have e := congrArg Subtype.val hit
  change (flows.magnetic s (flows.generator t mark) : V)=y at e
  simpa only [flows.magnetic_zero,flows.generator_zero,e,mark] using
    (show strength B (flows.magnetic s (flows.generator t mark))=strength B (flows.generator 0 mark) from
      d2.trans (by simpa only [flows.magnetic_zero] using d1))

/-- A stopping surface for the canonical rotation of a smooth circular input
is either everywhere perpendicular to the original generator in the measured
pairing, or globally isodynamic on that level. The stopping point, the full
lower good band, every one-sided jet and the uniform rotation bound persist. -/
theorem strongQS_circular_failure_degenerate_front {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {v o : V} {R₂ : ℝ} (vn : v≠0) (rp : 0<R₂)
    (circle : ∀ y : V, (y∈closure Ω ∧ grad ψ y=0) ↔ v ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂)
    (fail : ∃ y∈closure Ω, variation (K v o) B y≠0 ∨ act (K v o) ψ y≠0) :
    let G := {y : V | variation (K v o) B y=0 ∧ act (K v o) ψ y=0}
    ∃ (a : ℝ) (w : V), let S := {x∈closure Ω | ψ x=ψ w}
      w∈S ∧ G∉𝓝 w ∧ IsCompact S ∧ IsPathConnected S ∧ S⊆Ω ∧ (∀ x∈S, grad ψ x≠0) ∧
      0 < |ψ w-a| ∧ (∀ x∈closure Ω, grad ψ x=0 → ψ x=a) ∧
      (∀ x∈closure Ω, |ψ x-a| < |ψ w-a| → G∈𝓝 x) ∧
      (∀ x∈S, ∀ n : ℕ, iteratedFDeriv ℝ n (variation (K v o) B) x=0 ∧ iteratedFDeriv ℝ n (act (K v o) ψ) x=0) ∧
      (∃ η : ℝ, 0<η ∧ ∀ x∈closure Ω, |ψ x-ψ w| < η → η≤‖K v o x‖) ∧
      ((∀ x∈S, B x ⬝ᵥ u x=0) ∨ ∀ x∈S, strength B x=strength B w) := by
  intro G
  obtain ⟨a,w,iw,rw',pos,stop,axisFlux,lower⟩ := strongQS_smooth_circular_first_front ho he hq vn rp circle fail
  let S := {x∈closure Ω | ψ x=ψ w}
  have mark : w∈S := ⟨subset_closure iw,rfl⟩
  obtain ⟨compact,inside,regular⟩ := tokamak_regular_level_geometry ho hq.flux iw rw'
  have jets (x : V) (hx : x∈S) := tokamak_flux_defect_jets_on_level (a:=v) (o:=o) ho he hq pos axisFlux
    (fun y hy lt => show y∈G from mem_of_mem_nhds (lower y (subset_closure hy) lt)) x (inside hx) (by rw [hx.2])
  have van (x : V) (hx : x∈S) : variation (K v o) B x=0 ∧ act (K v o) ψ x=0 := by
    obtain ⟨b,d⟩ := jets x hx 0
    exact ⟨norm_eq_zero.mp (by simpa only [norm_iteratedFDeriv_zero,norm_zero] using congrArg norm b),
      norm_eq_zero.mp (by simpa only [norm_iteratedFDeriv_zero,norm_zero] using congrArg norm d)⟩
  have nb (x : V) (wx : x∈frontier Ω) : ψ x≠ψ w := fun eq =>
    wx.2 (ho.isOpen.interior_eq.symm ▸ inside ⟨wx.1,eq⟩)
  have band := regular_flux_rotation_band ho he hq.flux vn nb
    (fun x xi eq => regular x ⟨subset_closure xi,eq⟩)
    (fun x xi eq => (van x ⟨subset_closure xi,eq⟩).2)
    (fun x xi eq => sub_eq_zero.mp ((van x ⟨subset_closure xi,eq⟩).1))
  refine ⟨a,w,mark,stop,compact,strongQS_regular_flux_surface_pathConnected ho he hq (inside mark) (regular w mark),
    inside,regular,pos,axisFlux,lower,jets,band,?_⟩
  have pairing (y : V) (hy : y∈S) := strongQS_regular_level_pairing ho he hq (inside mark) (regular w mark) y hy.1 hy.2
  by_cases c : B w ⬝ᵥ u w=0
  · exact Or.inl fun y hy => (pairing y hy).trans c
  · right
    have vanish (y : V) (hy : y∈S) : alongB B y=0 := by
      by_contra nz
      have product : (B y ⬝ᵥ u y)*alongB B y≠0 := mul_ne_zero (fun h => c ((pairing y hy).symm.trans h)) nz
      apply stop
      exact strongQS_regular_front_whole_surface ho he hq v o (α:=a) (inside hy) (regular y hy)
        (hy.2.symm ▸ pos) (fun q hq' h => lower q hq' (by simpa only [hy.2] using h)) product w mark.1 hy.2.symm
    intro y hy
    exact strongQS_field_strength_constant_on_regular_level ho he hq (inside mark) (regular w mark)
      (fun q m val => vanish q ⟨m,val⟩) y hy.1 hy.2

#print axioms strongQS_field_strength_constant_on_regular_level
#print axioms strongQS_circular_failure_degenerate_front
end QSR.Target
