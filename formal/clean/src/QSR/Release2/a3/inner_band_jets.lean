import QSR.Release2.a3.inner_band

/-! Normal jets of one-sided complete isodynamic levels have a common
trace at each regular endpoint. No two-sided scalar profile is assumed. -/
noncomputable section
namespace QSR.GradedFront
open QSR.LocalJet QSR.Target QSR.Rotation QSR.RotationVariation QSR.FluxTransport
open QSR.TransverseFlux QSR.TokamakMeridionalObstruction Set Matrix Filter
open scoped Topology ContDiff

private theorem normalJet_smooth {Ω : Set V} {B : Field} {p ψ : Scalar}
    (he : Equilibrium Ω B p) (f : Flux Ω B p ψ) {x : V} (hx : x∈closure Ω)
    (reg : grad ψ x≠0) (n : ℕ) : ContDiffAt ℝ ∞ (normalJet ψ (strength B) n) x := by
  have sg := coordGradient.contDiff.contDiffAt.comp x ((smoothAt_of_near f.smoothFlux hx).fderiv_right (m:=∞) (by simp))
  have sn : ContDiffAt ℝ ∞ (fluxNormal ψ) x :=
    (((dotCLM.contDiff.contDiffAt.comp x sg).clm_apply sg).inv (dotProduct_self_eq_zero.not.mpr reg)).smul sg
  induction n with
  | zero =>
    have b := smoothAt_of_near he.smoothB hx
    exact (dotCLM.contDiff.contDiffAt.comp x b).clm_apply b
  | succ n ih => exact (ih.fderiv_right (m:=∞) (by simp)).clm_apply sn

private theorem flux_map {ψ : Scalar} {x : V} (sm : ContDiffAt ℝ ∞ ψ x) (reg : grad ψ x≠0) (S : Set ℝ) :
    map ψ (𝓝[ψ ⁻¹' S] x)=𝓝[S] (ψ x) := by
  have sur : LinearMap.range (fderiv ℝ ψ x).toLinearMap = ⊤ := by
    apply Module.Dual.range_eq_top_of_ne_zero
    intro eq
    exact reg (funext fun i => LinearMap.congr_fun eq (basisVec i))
  rw [nhdsWithin,map_inf_principal_preimage,(sm.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj sur]
  rfl

/-- A genuine inner isodynamic band alone determines all normal traces on
its limiting regular interior level. Profiles need only exist on the open band. -/
theorem flatH_of_inner_band {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (q : StrongQS Ω B p ψ u)
    {w : V} {α : ℝ} (inside : w∈Ω) (reg : grad ψ w≠0) (away : 0 < |ψ w-α|)
    (band : InnerIsoBand Ω B ψ α w) : flatH Ω B ψ w := by
  classical
  obtain ⟨ε,ep,hb⟩ := band
  let T := {s : ℝ | |s-ψ w|<ε ∧ |s-α| < |ψ w-α|}
  let D := Ω ∩ ψ ⁻¹' T
  have opT : IsOpen T := (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).inter
    (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const)
  have opD : IsOpen D := (show ContinuousOn ψ Ω from fun x hx =>
      (smoothAt_of_near q.flux.smoothFlux (subset_closure hx)).continuousAt.continuousWithinAt).isOpen_inter_preimage ho.isOpen opT
  have layer (s : T) := hb s s.2.1 s.2.2
  choose point pin pv pr pc using layer
  have onD (y : V) (hy : y∈D) : grad ψ y≠0 := by
    let s : T := ⟨ψ y,hy.2⟩
    obtain ⟨_,_,allReg⟩ := tokamak_regular_level_geometry ho q.flux (pin s) (pr s)
    exact allReg y ⟨subset_closure hy.1,(pv s).symm⟩
  have profiles (j : ℕ) : ∃ G : ℝ → ℝ, ∀ y∈D, normalJet ψ (strength B) j y=G (ψ y) := by
    induction j with
    | zero =>
      refine ⟨fun s => if mem : s∈T then strength B (point ⟨s,mem⟩) else 0,?_⟩
      intro y hy
      have mem : ψ y∈T := hy.2
      dsimp only
      rw [dif_pos mem]
      exact pc ⟨ψ y, hy.2⟩ y ⟨subset_closure hy.1,(pv ⟨ψ y,hy.2⟩).symm⟩
    | succ j ih =>
      obtain ⟨G,eq⟩ := ih
      refine ⟨deriv G,?_⟩
      intro y hy
      have dg : fderiv ℝ ψ y ≠ 0 := by
        intro e
        exact onD y hy (funext fun i => by simp [grad,e])
      have chain := QSR.RegularProfile.fderiv_of_factor (P:=G) (by simp : (1 : WithTop ℕ∞) ≤ ∞)
        (normalJet_smooth he q.flux (subset_closure hy.1) (onD y hy) j)
        (smoothAt_of_near q.flux.smoothFlux (subset_closure hy.1)) dg
        (show normalJet ψ (strength B) j =ᶠ[𝓝 y] G ∘ ψ from by filter_upwards [opD.mem_nhds hy] with z hz using eq z hz)
      change fderiv ℝ (normalJet ψ (strength B) j) y (fluxNormal ψ y)=_
      rw [chain,ContinuousLinearMap.smul_apply,smul_eq_mul,show fderiv ℝ ψ y (fluxNormal ψ y)=1 from first_normal_flux (onD y hy),mul_one]
  obtain ⟨_,intS,regS⟩ := tokamak_regular_level_geometry ho q.flux inside reg
  let U := {s : ℝ | |s-α| < |ψ w-α|}
  have m (x : V) (hx : x∈level Ω ψ w) : map ψ (𝓝[ψ ⁻¹' U] x)=𝓝[U] (ψ w) :=
    (flux_map (smoothAt_of_near q.flux.smoothFlux hx.1) (regS x hx) U).trans (congrArg (𝓝[U] ·) hx.2)
  have mw : w∈level Ω ψ w := ⟨subset_closure inside,rfl⟩
  have wc : w∈closure (ψ ⁻¹' U) := closure_mono inter_subset_right
    (tokamak_regular_flux_front_closure ho.isOpen inside (smoothAt_of_near q.flux.smoothFlux mw.1).continuousAt away reg)
  haveI := mem_closure_iff_nhdsWithin_neBot.mp wc
  haveI : (𝓝[U] (ψ w)).NeBot := m w mw ▸ (inferInstance : (map ψ (𝓝[ψ ⁻¹' U] w)).NeBot)
  intro j
  obtain ⟨G,eq⟩ := profiles j
  have lim (x : V) (hx : x∈level Ω ψ w) : Tendsto G (𝓝[U] (ψ w)) (𝓝 (normalJet ψ (strength B) j x)) := by
    rw [←m x hx,tendsto_map'_iff]
    have cp := (smoothAt_of_near q.flux.smoothFlux hx.1).continuousAt
    have close : ∀ᶠ y in 𝓝 x, |ψ y - ψ w| < ε := (cp.sub continuousAt_const).abs.eventually_lt_const (by simpa [hx.2] using ep)
    have equal : G ∘ ψ =ᶠ[𝓝[ψ ⁻¹' U] x] normalJet ψ (strength B) j := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds close,
        mem_nhdsWithin_of_mem_nhds (ho.isOpen.mem_nhds (intS hx))] with y low near iy using (eq y ⟨iy,near,low⟩).symm
    exact ((normalJet_smooth he q.flux hx.1 (regS x hx) j).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' equal.symm
  intro x hx
  exact tendsto_nhds_unique (lim x hx) (lim w mw)

/-- Under zero original pairing at a symmetric-side stopping level, a
finite first nonconstant strength jet must already occur at order one. -/
theorem finiteH_zero_pairing_order_one {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (q : StrongQS Ω B p ψ u) {a o w : V} {α : ℝ}
    (an : a≠0) (side : LowerSide Ω B ψ a o α w)
    (zeroC : vanishes Ω ψ (pairing B u) w) (hf : finiteH Ω B ψ w) :
    constant Ω ψ (strength B) w ∧ ¬constant Ω ψ (normalJet ψ (strength B) 1) w := by
  obtain ⟨j,jp,low,bad⟩ := hf
  have h₀ := low 0 jp
  refine ⟨h₀,fun h₁ => ?_⟩
  exact bad (flatH_of_inner_band ho he q side.inside side.regular side.away
    (zero_pairing_inner_isodynamic_band ho he q an side zeroC h₀ h₁) j)

#print axioms flatH_of_inner_band
#print axioms finiteH_zero_pairing_order_one
end QSR.GradedFront
