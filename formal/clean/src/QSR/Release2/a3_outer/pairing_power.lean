import QSR.Release2.a3_outer.pairing_profile
import QSR.Release2.a3_turn.turn_chart_division

/-! Signed leading coefficient and two-sided quantitative control on every
point of every sufficiently close closed-domain flux level. -/
noncomputable section
namespace QSR.OuterPairing
open QSR.LocalJet QSR.Target QSR.FluxTransport QSR.TransverseFlux QSR.GradedFront QSR.TurnChart
open Set Filter Metric
open scoped Topology ContDiff

private theorem divide_germ (G : ℝ→ℝ) (c : ℝ) (n : ℕ)
    (smooth : ∀ᶠ t in 𝓝 c,ContDiffAt ℝ ∞ G t)
    (zeros : ∀ k<n,iteratedDeriv k G c=0) :
    ∃ F : ℝ→ℝ, (∀ᶠ s in 𝓝 (0:ℝ),ContDiffAt ℝ ∞ F s ∧ G (c+s)=s^n*F s) ∧
      (n.factorial:ℝ)*F 0=iteratedDeriv n G c := by
  obtain ⟨r,rp,near⟩ := Metric.mem_nhds_iff.mp smooth
  let f (p : Plane) := G (c+p.1)
  have sf (p : Plane) (hp : p∈strip r univ) : ContDiffAt ℝ ∞ f p := by
    have z : c+p.1∈ball c r := by simpa only [mem_ball,Real.dist_eq,add_sub_cancel_left] using abs_lt.mpr hp.1
    have h : ContDiffAt ℝ ∞ G (c+p.1) := near z
    exact h.comp p (contDiffAt_const.add contDiffAt_fst)
  have jet (k : ℕ) (u : ℝ) : radialJet k f u=iteratedDeriv k G c := by
    change iteratedDeriv k (fun s => G (c+s)) 0=_
    simp only [iteratedDeriv_comp_const_add,add_zero]
  obtain ⟨g,sg,fac,lead⟩ := divide_zero_jets_identified n rp isOpen_univ f sf (fun k hk t _ => (jet k t).trans (zeros k hk))
  let F := fun s : ℝ => g (s,0)
  suffices (∀ᶠ s in 𝓝 (0:ℝ),ContDiffAt ℝ ∞ F s ∧ G (c+s)=s^n*F s) from
    ⟨F,this,(lead 0 (mem_univ _)).trans (jet n 0)⟩
  filter_upwards [isOpen_Ioo.mem_nhds (show (0:ℝ)∈Ioo (-r) r from ⟨neg_neg_of_pos rp,rp⟩)] with s hs
  have hz : (s,(0:ℝ))∈strip r univ := ⟨hs,mem_univ _⟩
  exact ⟨(sg _ hz).comp s (contDiffAt_id.prodMk contDiffAt_const),fac _ hz⟩

/-- The order is the first nonvanishing physical normal trace. Its coefficient
is the same smooth function of the signed real flux offset across the entire
nearby closed-domain level. Includes both lower and upper multiplicative bounds. -/
theorem finite_pairing_power_band {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {w : V} (iw : w∈Ω) (rw : grad ψ w≠0) (finite : finiteC Ω B u ψ w) :
    ∃ (n : ℕ) (F : ℝ→ℝ) (δ : ℝ), 0<n ∧ 0<δ ∧ F 0≠0 ∧
      (∀ k<n,vanishes Ω ψ (normalJet ψ (pairing B u) k) w) ∧
      (∀ x∈level Ω ψ w,normalJet ψ (pairing B u) n x=(n.factorial:ℝ)*F 0) ∧
      (∀ s : ℝ,|s| < δ → ContDiffAt ℝ ∞ F s ∧ |F 0|/2 ≤ |F s| ∧ |F s| ≤ 2*|F 0|) ∧
      ∀ x∈closure Ω,|ψ x-ψ w| < δ →
        x∈Ω ∧ grad ψ x≠0 ∧ pairing B u x=(ψ x-ψ w)^n*F (ψ x-ψ w) ∧
        |F 0|/2*|ψ x-ψ w|^n ≤ |pairing B u x| ∧ |pairing B u x| ≤ 2*|F 0| * |ψ x-ψ w|^n := by
  obtain ⟨n,np,low,no⟩ := finite
  obtain ⟨G,profile⟩ := pairing_profile_jets dom eq qs iw rw
  have main := profile.self_of_nhds
  have jet (x : V) (hx : x∈level Ω ψ w) := (main.2 x hx.1 hx.2).2.2
  have zeros (k : ℕ) (hk : k<n) : iteratedDeriv k G (ψ w)=0 :=
    (jet w ⟨subset_closure iw,rfl⟩ k).symm.trans (low k hk w ⟨subset_closure iw,rfl⟩)
  have nz : iteratedDeriv n G (ψ w)≠0 := fun h => no (fun x hx => (jet x hx n).trans h)
  obtain ⟨F,raw,leading⟩ := divide_germ G (ψ w) n (profile.mono fun _ h => h.1) zeros
  have fn : F 0≠0 := fun h => nz (by rw [←leading,h,mul_zero])
  have val := raw.self_of_nhds.1.continuousAt.abs
  have lowF := continuousAt_const.eventually_lt val (show |F 0|/2 < |F 0| by linarith [abs_pos.mpr fn])
  have hiF := val.eventually_lt continuousAt_const (show |F 0| < 2*|F 0| by linarith [abs_pos.mpr fn])
  have shifted : Tendsto (fun s : ℝ => ψ w+s) (𝓝 0) (𝓝 (ψ w)) := by
    have ct : Continuous (fun s : ℝ => ψ w+s) := continuous_const.add continuous_id
    simpa only [add_zero] using (ct.continuousAt (x:=(0:ℝ))).tendsto
  obtain ⟨δ,dp,band⟩ := Metric.mem_nhds_iff.mp (raw.and ((shifted.eventually profile).and (lowF.and hiF)))
  have all (s : ℝ) (hs : |s| < δ) := band (show s∈ball (0:ℝ) δ from by simpa only [mem_ball,Real.dist_eq,sub_zero] using hs)
  refine ⟨n,F,δ,np,dp,fn,low,fun x hx => (jet x hx n).trans leading.symm,
    fun s hs => ⟨(all s hs).1.1,(all s hs).2.2.1.le,(all s hs).2.2.2.le⟩,?_⟩
  intro x hx small
  let s := ψ x-ψ w
  have coord : ψ w+s=ψ x := by dsimp [s];ring
  have data := all s small
  have phys := data.2.1.2 x hx coord.symm
  have same : pairing B u x=s^n*F s :=
    (phys.2.2 0).trans (by simpa only [iteratedDeriv_zero] using data.1.2)
  refine ⟨phys.1,phys.2.1,same,?_,?_⟩
  · rw [same,abs_mul,abs_pow,mul_comm (|s|^n)]
    exact mul_le_mul_of_nonneg_right data.2.2.1.le (pow_nonneg (abs_nonneg s) n)
  · rw [same,abs_mul,abs_pow,mul_comm (|s|^n)]
    exact mul_le_mul_of_nonneg_right data.2.2.2.le (pow_nonneg (abs_nonneg s) n)

/-- Uniform signed leading coefficient in the original flux coordinate.
The same tolerance works simultaneously for every closed-domain point on
either punctured side. -/
theorem finite_pairing_uniform_leading {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {w : V} (iw : w∈Ω) (reg : grad ψ w≠0) (finite : finiteC Ω B u ψ w) :
    ∃ (n : ℕ) (a : ℝ),0<n ∧ a≠0 ∧
      (∀ x∈level Ω ψ w,normalJet ψ (pairing B u) n x=(n.factorial:ℝ)*a) ∧
      ∀ ε>0,∃ δ>0,∀ x∈closure Ω,0 < |ψ x-ψ w| → |ψ x-ψ w| < δ →
        |pairing B u x/(ψ x-ψ w)^n-a| < ε := by
  obtain ⟨n,F,r,np,rp,fn,_,trace,sm,band⟩ := finite_pairing_power_band dom eq qs iw reg finite
  refine ⟨n,F 0,np,fn,trace,?_⟩
  intro ε ep
  have ct : ContinuousAt F 0 := (sm 0 (by simpa only [abs_zero] using rp)).1.continuousAt
  obtain ⟨δ,dp,uniform⟩ := Metric.mem_nhds_iff.mp (ct.tendsto.eventually (Metric.ball_mem_nhds (F 0) ep))
  refine ⟨min r δ,lt_min rp dp,?_⟩
  intro x hx pos small
  let s := ψ x-ψ w
  have lead := (band x hx (lt_min_iff.mp small).1).2.2.1
  have b : s∈ball (0:ℝ) δ := by simpa only [mem_ball,Real.dist_eq,sub_zero] using (lt_min_iff.mp small).2
  have val : pairing B u x/s^n=F s := by rw [lead];exact mul_div_cancel_left₀ _ (pow_ne_zero n (abs_pos.mp pos))
  change |pairing B u x/s^n-F 0| < ε
  rw [val,←Real.dist_eq]
  exact uniform b

#print axioms finite_pairing_uniform_leading
#print axioms finite_pairing_power_band
end QSR.OuterPairing
