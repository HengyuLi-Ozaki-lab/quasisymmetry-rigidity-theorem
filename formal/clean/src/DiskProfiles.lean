import InitialDisk
import QSR.Release2.w1_scalar.normal_ray
import QSR.Release2.mb.stopping_orbits
import half_glue
import half_line

/-! Two-sided smooth representatives at the actual magnetic-axis value.
Only one ray is used. The pressure is allowed to have a nonsmooth input
representative. The smoothness here is that of the physical fields. -/
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet QSR.AxisData QSR.Physical QSR.Projection
open QSR.Projection.Gauged QSR.Projection.Gauged.Taylor QSR.FluxTransport
open QSR.Whitney Set Filter Matrix
open scoped ContDiff Topology

namespace AxisProfile

/-- Multiply the even germ by t before applying the odd descent construction. -/
theorem even (f : ℝ → ℝ) (sm : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ f t)
    (sym : ∀ᶠ t in 𝓝 0, f (-t) = f t) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ ∀ᶠ t in 𝓝 0, f t = G (t^2) := by
  let m := fun t : ℝ => t * f t
  have ms : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ m t :=
    sm.mono fun _ h => contDiffAt_id.mul h
  have mo : ∀ᶠ t in 𝓝 0, m (-t) = -m t := by
    filter_upwards [sym] with t h
    simp [m,h]
  obtain ⟨g,gs,odd,loc⟩ := smooth_odd_representative m ms mo
  obtain ⟨D,hc,hd,expansion⟩ := odd_half_chain g gs odd
  obtain ⟨G,smooth,agree⟩ := extend_right_chain D hc hd
  have off : f =ᶠ[𝓝[≠] 0] fun t => G (t^2) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds loc,self_mem_nhdsWithin] with t eq nt
    apply mul_left_cancel₀ (show t≠0 from nt)
    rw [agree _ (sq_nonneg _)]
    exact eq.symm.trans (expansion t)
  have zero : f 0 = G (0^2) := by
    have gt : ContinuousAt (fun t : ℝ => G (t^2)) 0 :=
      smooth.continuous.continuousAt.comp (continuousAt_id.pow 2)
    exact tendsto_nhds_unique_of_eventuallyEq
      (sm.self_of_nhds.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (gt.tendsto.mono_left nhdsWithin_le_nhds) off
  refine ⟨G,smooth,?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp off] with t h
  by_cases ht : t=0
  · exact ht.symm ▸ zero
  exact h ht

theorem sign {a b e : ℝ} (hn : e≠0) (hb : a≠b)
    (sample : ∀ᶠ t in 𝓝 (0:ℝ), a+e*t^2∈uIcc a b) :
    ∀ s∈uIcc a b, 0≤(s-a)/e := by
  obtain ⟨t,ht,tp⟩ := ((sample.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a:=0) (s:=Ioi (0:ℝ)))).exists
  have sq : 0<t^2 := sq_pos_of_pos tp
  intro s hs
  rcases lt_or_gt_of_ne hb with hab|hba
  · rw [uIcc_of_le hab.le] at ht hs
    have ep : 0<e := lt_of_not_ge fun en => by
      have neg := mul_neg_of_neg_of_pos (lt_of_le_of_ne en hn) sq
      linarith [ht.1]
    exact div_nonneg (sub_nonneg.mpr hs.1) ep.le
  · rw [uIcc_of_ge hba.le] at ht hs
    have en : e<0 := lt_of_not_ge fun ep => by
      have pos := mul_pos (lt_of_le_of_ne ep hn.symm) sq
      linarith [ht.2]
    rw [div_eq_mul_inv]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hs.2) (inv_nonpos.mpr en.le)

variable {Ω : Set V} {B u : Target.Field} {p Ψ f : Scalar} {x : V}

/-- Smooth on a two-sided value neighborhood and representing f on *whole*
levels meeting it, including the critical one. -/
theorem from_levels (ho : Domain Ω) (hf : Flux Ω B p Ψ) (hx : x ∈ closure Ω)
    (crit : grad Ψ x = 0) (sm : ∀ y ∈ Ω, ContDiffAt ℝ ∞ f y)
    (level : ∀ z ∈ Ω, ∀ y ∈ closure Ω, Ψ y = Ψ z → f y = f z) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧
      ∀ᶠ t in 𝓝 (Ψ x), ∀ y ∈ closure Ω, Ψ y = t → f y = G t := by
  obtain ⟨e,X,eunit,_,xs,_,flux⟩ := QSR.WeakScalar.flux_critical_normal_ray ho hf hx crit
  have en : e ≠ 0 := by rcases eunit with rfl|rfl <;> norm_num
  have fs : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ (f ∘ X) t :=
    xs.mono fun t h => (sm _ h.2).comp t h.1
  have neg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using continuous_neg.tendsto (0:ℝ)
  have ev : ∀ᶠ t in 𝓝 0, (f ∘ X) (-t) = (f ∘ X) t := by
    filter_upwards [xs,flux,neg.eventually xs,neg.eventually flux] with t xi ht yi hnt
    exact level _ xi.2 _ (subset_closure yi.2) (by rw [hnt,ht,neg_sq])
  obtain ⟨g,gs,ge⟩ := even _ fs ev
  obtain ⟨a,b,ab,ends⟩ := tokamak_flux_endpoints ho hf
  have ax := (ends x hx).1.mpr crit
  subst a
  let d := fun s : ℝ => (s-Ψ x)/e
  have ds : ContDiff ℝ ∞ d := (contDiff_id.sub contDiff_const).div_const e
  have d0 : d (Ψ x)=0 := by simp [d]
  have dt : Tendsto d (𝓝 (Ψ x)) (𝓝 0) := d0 ▸ ds.continuous.continuousAt
  have rt : Tendsto (fun s => Real.sqrt (d s)) (𝓝 (Ψ x)) (𝓝 0) := by
    simpa using Real.continuous_sqrt.continuousAt.tendsto.comp dt
  have samp : ∀ᶠ t in 𝓝 0, Ψ x+e*t^2 ∈ uIcc (Ψ x) b := by
    filter_upwards [xs,flux] with t ht h
    rw [← h]
    exact (ends (X t) (subset_closure ht.2)).2.2
  refine ⟨g ∘ d,gs.comp ds,?_⟩
  filter_upwards [rt.eventually ge,rt.eventually xs,rt.eventually flux] with s eq xi label
  intro y hy kys
  have pos : 0 ≤ d s := sign en ab samp s (kys ▸ (ends y hy).2.2)
  have hit : Ψ x + e*d s=s := by dsimp [d]; field_simp [en]
  have sq := Real.sq_sqrt pos
  rw [sq,hit] at label
  rw [sq] at eq
  exact (level _ xi.2 y hy (kys.trans label.symm)).trans eq

/-- Replace an arbitrary representative at all axis-near levels without
changing any of its represented values on the closed domain. -/
theorem pressure_rep (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hf : Flux Ω B p Ψ) (hx : x ∈ closure Ω) (crit : grad Ψ x = 0) :
    ∃ P : ℝ → ℝ, (∀ y ∈ closure Ω, p y = P (Ψ y)) ∧
      ∀ᶠ t in 𝓝 (Ψ x), ContDiffAt ℝ ∞ P t := by
  classical
  obtain ⟨L,lp⟩ := hf.pressureProfile
  obtain ⟨g,gs,h⟩ := from_levels ho hf hx crit (f:=p)
    (fun _ hy => smoothAt_of_near he.smoothP (subset_closure hy))
    (fun z hz y hy eq => by rw [lp y hy,lp z (subset_closure hz),eq])
  obtain ⟨J,sj,op,mem⟩ := _root_.mem_nhds_iff.mp h
  let P := J.piecewise g L
  refine ⟨P,?_,?_⟩
  · intro y hy
    by_cases ys : Ψ y ∈ J
    · exact (sj ys y hy rfl).trans (Set.piecewise_eq_of_mem _ _ _ ys).symm
    exact (lp _ hy).trans (Set.piecewise_eq_of_not_mem _ _ _ ys).symm
  · filter_upwards [op.mem_nhds mem] with t ht
    apply gs.contDiffAt.congr_of_eventuallyEq
    filter_upwards [op.mem_nhds ht] with s hs
    exact Set.piecewise_eq_of_mem _ _ _ hs

/-- On every regular level the covector law gives constant generator
pairing. On the critical level both factors are calibrated by Axis. -/
theorem pair_rep (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p Ψ u) (hx : x ∈ closure Ω) (crit : grad Ψ x = 0) :
    ∃ C : ℝ → ℝ, ContDiff ℝ ∞ C ∧
      ∀ᶠ t in 𝓝 (Ψ x), ∀ y ∈ closure Ω, Ψ y = t → u y ⬝ᵥ B y = C t := by
  apply from_levels ho hq.flux hx crit (f:=fun y => u y ⬝ᵥ B y)
  · intro y hy
    have su := smoothAt_of_near hq.smoothU (subset_closure hy)
    have sb := smoothAt_of_near he.smoothB (subset_closure hy)
    exact (dotCLM.contDiff.contDiffAt.comp y su).clm_apply sb
  · intro z hz y hy eq
    by_cases reg : grad Ψ z ≠ 0
    · rw [dotProduct_comm (u y),dotProduct_comm (u z)]
      exact strongQS_regular_level_pairing ho he hq hz reg y hy eq
    have zc : grad Ψ z = 0 := not_not.mp reg
    obtain ⟨_,_,_,ends⟩ := tokamak_flux_endpoints ho hq.flux
    have yc := (ends y hy).1.mp (eq.trans ((ends z (subset_closure hz)).1.mpr zc))
    obtain ⟨c,q,K,lam,e,ax⟩ := physical_axis ho he hq
    obtain ⟨sy,uy,_⟩ := ax.data _ hy yc
    obtain ⟨sz,uz,_⟩ := ax.data _ (subset_closure hz) zc
    rw [uy,uz,smul_dotProduct,smul_dotProduct]
    exact congrArg (fun t : ℝ => c • t) (sy.trans sz.symm)

/-- The two physical profiles exist at every critical value. No circularity
or assumption on the given pressure representative is used. -/
theorem representatives (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p Ψ u) (hx : x ∈ closure Ω) (crit : grad Ψ x = 0) :
    ∃ P C : ℝ → ℝ, (∀ y ∈ closure Ω, p y = P (Ψ y)) ∧
      (∀ᶠ t in 𝓝 (Ψ x), ContDiffAt ℝ ∞ P t) ∧ ContDiff ℝ ∞ C ∧
      ∀ z ∈ Ω, grad Ψ z = 0 → (fun y => u y ⬝ᵥ B y) =ᶠ[𝓝 z] C ∘ Ψ := by
  obtain ⟨P,pm,sp⟩ := pressure_rep ho he hq.flux hx crit
  obtain ⟨C,sc,cm⟩ := pair_rep ho he hq hx crit
  refine ⟨P,C,pm,sp,sc,?_⟩
  intro z hz zc
  have val := QSR.EndpointProfile.flux_axis_value_constant hq.flux
    (subset_closure hz) hx zc crit
  rw [←val] at cm
  have cont := (smoothAt_of_near hq.flux.smoothFlux (subset_closure hz)).continuousAt
  filter_upwards [cont.eventually cm,ho.isOpen.mem_nhds hz] with y hy mem
  exact hy y (subset_closure mem) rfl

end AxisProfile
end QSR.Integration
