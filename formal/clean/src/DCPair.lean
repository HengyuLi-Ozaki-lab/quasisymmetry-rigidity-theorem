import DCGeometry

/-! Uniform control of the pairing on full thin bands, without any irrationality
hypothesis. For a vanishing pairing the tolerance precedes the band width.
The phase is constant along both physical directions locally on Z. -/
noncomputable section
namespace QSR.DC
open QSR.FrontCarleman QSR.LocalJet QSR.Target QSR.TransverseFlux QSR.GradedFront
open QSR.RotationVariation QSR.FluxTransport Set Filter Metric
open scoped ContDiff Topology

variable {Ω W Z : Set V} {B u : Target.Field} {p ψ : Scalar}
  {a o w x : V} {α r l ε : ℝ} {q χ : Smooth}

theorem pairing_close (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (side : LowerSide Ω B ψ a o α w) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ r, r < R → ∀ x ∈ band Ω ψ w r,
      |pairing B u x - pairing B u w| < ε := by
  have cont : ContinuousOn (pairing B u) Ω := by
    intro x hx
    have sb := (smoothAt_of_near he.smoothB (subset_closure hx))
    have su := (smoothAt_of_near hq.smoothU (subset_closure hx))
    exact ((dotCLM.contDiff.contDiffAt.comp x sb).clm_apply su).continuousAt.continuousWithinAt
  have op : IsOpen {x ∈ Ω | |pairing B u x - pairing B u w| < ε} :=
    (cont.sub continuousOn_const).abs.isOpen_inter_preimage ho.isOpen isOpen_Iio
  have sub : level Ω ψ w ⊆ {x ∈ Ω | |pairing B u x - pairing B u w| < ε} := by
    intro x hx
    have eq : pairing B u x = pairing B u w :=
      strongQS_regular_level_pairing ho he hq side.inside side.regular x hx.1 hx.2
    exact ⟨(tokamak_regular_level_geometry ho hq.flux side.inside side.regular).2.1 hx,
      by simpa [eq] using hε⟩
  obtain ⟨R,hR,inc⟩ := narrow_bands ho hq.flux op sub
  exact ⟨R,hR,fun r hr _ hx => (inc r hr hx).2⟩

def PairSplit (Ω : Set V) (B u : Target.Field) (ψ : Scalar) (w : V) (r ε : ℝ) : Prop :=
  (pairing B u w = 0 ∧ ∀ x ∈ band Ω ψ w r, |pairing B u x| < ε) ∨
  (pairing B u w ≠ 0 ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
    ∀ x ∈ band Ω ψ w r, |pairing B u w| / 2 < σ * pairing B u x)

theorem pairing_split (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (side : LowerSide Ω B ψ a o α w) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ r, r < R → PairSplit Ω B u ψ w r ε := by
  by_cases z : pairing B u w = 0
  · obtain ⟨R,hR,f⟩ := pairing_close ho he hq side hε
    exact ⟨R,hR,fun r hr => .inl ⟨z,fun x hx => by simpa [z] using f r hr x hx⟩⟩
  obtain ⟨R,hR,f⟩ := pairing_close ho he hq side (half_pos (abs_pos.mpr z))
  refine ⟨R,hR,?_⟩
  intro r hr
  right
  refine ⟨z,?_⟩
  rcases lt_or_gt_of_ne z with neg | pos
  · refine ⟨-1,.inr rfl,?_⟩
    intro x hx
    have e := (abs_lt.mp (f r hr x hx)).2
    rw [abs_of_neg neg] at e ⊢
    linarith
  · refine ⟨1,.inl rfl,?_⟩
    intro x hx
    have e := (abs_lt.mp (f r hr x hx)).1
    rw [abs_of_pos pos] at e ⊢
    linarith

theorem Prepared.cut_generator (g : Prepared Ω W Z B p ψ a o w l r q χ)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) (x : V) :
    act u χ.value x = 0 := by
  unfold act
  by_cases hx : x ∈ Ω
  · have dt := ((smoothAt_of_near hq.flux.smoothFlux (subset_closure hx)).differentiableAt
      (by simp)).hasFDerivAt.sub_const (ψ w)
    have dp := ((cutProfile_smooth r).differentiable (by simp) (ψ x - ψ w)).hasFDerivAt
    rw [g.value,(cut_germ ho hx ψ w r).fderiv_eq]
    change fderiv ℝ (cutProfile r ∘ (fun y => ψ y - ψ w)) x (u x) = 0
    rw [(dp.comp x dt).fderiv,ContinuousLinearMap.comp_apply,
      (interior_identities ho he hq hx).1,map_zero]
  · have out : x ∉ tsupport χ.value := fun e => hx (g.within (g.cut.support e))
    rw [(not_mem_tsupport_iff_eventuallyEq.mp out).fderiv_eq]
    simp

theorem phase_along (hf : Flux Ω B p ψ) (zo : IsOpen Z)
    (phase : ∀ x ∈ Z, q x = Real.exp (-l*(orientation ψ w α*(ψ x-ψ w))))
    (hx : x ∈ Z) (ix : x ∈ Ω) (v : V) (tang : fderiv ℝ ψ x v = 0) :
    fderiv ℝ q.value x v = 0 := by
  let f := fun t : ℝ => Real.exp (-l*(orientation ψ w α*(t-ψ w)))
  have fe : q.value =ᶠ[𝓝 x] f ∘ ψ :=
    (zo.eventually_mem hx).mono fun _ h => phase _ h
  have ds := ((smoothAt_of_near hf.smoothFlux (subset_closure ix)).differentiableAt
    (by simp)).hasFDerivAt
  have diff : DifferentiableAt ℝ f (ψ x) := by unfold f; fun_prop
  rw [fe.fderiv_eq,(diff.hasFDerivAt.comp x ds).fderiv,ContinuousLinearMap.comp_apply,tang,map_zero]

theorem Prepared.phase_tangent (g : Prepared Ω W Z B p ψ a o w l r q χ)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) (zo : IsOpen Z)
    (phase : ∀ x ∈ Z, q x = Real.exp (-l*(orientation ψ w α*(ψ x-ψ w))))
    (hx : x ∈ band Ω ψ w r) : act B q.value x = 0 ∧ act u q.value x = 0 :=
  ⟨phase_along hq.flux zo phase (g.second hx) (g.within hx) (B x)
      ((eval_grad ψ x (B x)).symm.trans (hq.flux.fieldTangent x (g.within hx))),
    phase_along hq.flux zo phase (g.second hx) (g.within hx) (u x)
      (interior_identities ho he hq (g.within hx)).1⟩

end QSR.DC
