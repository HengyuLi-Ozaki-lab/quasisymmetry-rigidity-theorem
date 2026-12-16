import AxisData
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Analytic.Uniqueness

/-! A real periodic extension. A return of values is first upgraded to a
return of germs by ODE uniqueness, then glued across the half-open cut. -/
noncomputable section
namespace QSR.AxisData.MagneticArc
open QSR.LocalJet QSR.Target Filter Set
open scoped ContDiff Topology

variable {Ω : Set V} {B : Target.Field} {ψ p : Scalar} {x : V}
  {I : Set ℝ} {γ : ℝ → V}

theorem seam (arc : MagneticArc Ω B ψ x I γ) (he : Equilibrium Ω B p)
    {a P : ℝ} (ha : a ∈ I) (hb : a+P ∈ I) (ret : γ a = γ (a+P)) :
    γ =ᶠ[𝓝 a] fun t => γ (t+P) := by
  have hs : ContDiffAt ℝ 1 B (γ a) :=
    (smoothAt_of_near he.smoothB (subset_closure (arc.points a ha).1)).of_le (by simp)
  obtain ⟨K,S,nb,lip⟩ := hs.exists_lipschitzOnWith
  have f : ∀ᶠ t in 𝓝 a, HasDerivAt γ (B (γ t)) t ∧ γ t ∈ S := by
    filter_upwards [arc.timeOpen.mem_nhds ha,(arc.points a ha).2.2.1.continuousAt.preimage_mem_nhds nb]
      with t ht hS
    exact ⟨(arc.points t ht).2.2.1,hS⟩
  have nb' : S ∈ 𝓝 (γ (a+P)) := ret ▸ nb
  have ta : Tendsto (fun t => t+P) (𝓝 a) (𝓝 (a+P)) := (continuousAt_id.add continuousAt_const)
  have g : ∀ᶠ t in 𝓝 a, HasDerivAt (fun s => γ (s+P)) (B (γ (t+P))) t ∧ γ (t+P) ∈ S := by
    filter_upwards [ta (arc.timeOpen.mem_nhds hb),
      ta ((arc.points _ hb).2.2.1.continuousAt.preimage_mem_nhds nb')] with t ht hS
    refine ⟨?_,hS⟩
    simpa [Function.comp_def] using
      ((arc.points (t+P) ht).2.2.1.scomp t ((hasDerivAt_id' t).add_const P))
  exact ODE_solution_unique_of_eventually (v:=fun _ => B) (s:=fun _ => S)
    (Eventually.of_forall fun _ => lip) f g ret

theorem periodic_extension (arc : MagneticArc Ω B ψ x I γ) (he : Equilibrium Ω B p) :
    ∃ (P : ℝ) (z : ℝ → V), 0 < P ∧ Function.Periodic z P ∧ EqOn z γ I ∧
      MagneticArc Ω B ψ x univ z := by
  obtain ⟨a,ha,b,hb,lt,ret⟩ : ∃ a ∈ I, ∃ b ∈ I, a < b ∧ γ a = γ b := by
    obtain ⟨a,ha,b,hb,n,ret⟩ := arc.returns
    rcases lt_or_gt_of_ne n with l|l
    · exact ⟨a,ha,b,hb,l,ret⟩
    · exact ⟨b,hb,a,ha,l,ret.symm⟩
  let P := b-a
  have pos : 0 < P := sub_pos.mpr lt
  have bp : a+P = b := by unfold P; ring
  have gl := arc.seam he ha (show a+P ∈ I by rwa [bp]) (by rwa [bp])
  let z := fun t => γ (toIcoMod pos a t)
  have per : Function.Periodic z P := fun t => by simp only [z,toIcoMod_add_right]
  have localize : ∀ t ∈ Ico a (a+P), z =ᶠ[𝓝 t] γ := by
    intro t ht
    rcases ht.1.eq_or_lt with e | l
    · subst t
      filter_upwards [gl,gt_mem_nhds (show a < a+P by linarith),
        lt_mem_nhds (show a-P < a by linarith)] with y h yl yr
      by_cases ge : a ≤ y
      · simp only [z,(toIcoMod_eq_self pos).mpr (show y ∈ Ico a (a+P) from ⟨ge,yl⟩)]
      · have sub : y+P ∈ Ico a (a+P) := ⟨by linarith,by linarith⟩
        rw [← per y]
        simpa only [z,(toIcoMod_eq_self pos).mpr sub] using h.symm
    · filter_upwards [Ioo_mem_nhds l ht.2] with y hy
      simp only [z,(toIcoMod_eq_self pos).mpr (show y ∈ Ico a (a+P) from ⟨hy.1.le,hy.2⟩)]
  have inside : Ico a (a+P) ⊆ I :=
    Ico_subset_Icc_self.trans (arc.timeConvex.ordConnected.out ha (by rwa [bp]))
  have point (t : ℝ) : z t ∈ Ω ∧ grad ψ (z t) = 0 ∧ HasDerivAt z (B (z t)) t ∧ AnalyticAt ℝ z t := by
    have h := toIcoMod_mem_Ico pos a t
    let n := toIcoDiv pos a t
    let f := fun u : ℝ => u - n • P
    have rep : f t = toIcoMod pos a t := rfl
    have loc : z =ᶠ[𝓝 t] γ ∘ f := by
      have ft : Tendsto f (𝓝 t) (𝓝 (toIcoMod pos a t)) := (continuousAt_id.sub continuousAt_const)
      filter_upwards [ft.eventually (localize _ h)] with y hy
      change z (y - n • P) = γ (f y) at hy
      simpa only [z,toIcoMod_sub_zsmul] using hy
    obtain ⟨i,c,d,az⟩ := arc.points (f t) (inside h)
    refine ⟨i,c,?_,?_⟩
    · apply HasDerivAt.congr_of_eventuallyEq _ loc
      simpa only [one_smul,Function.comp_def, f, rep] using d.scomp t ((hasDerivAt_id' t).sub_const (n • P))
    · exact (az.comp (f:=f) (analyticAt_id.sub analyticAt_const)).congr loc.symm
  have same : EqOn z γ I :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜:=ℝ)
      (fun t _ => (point t).2.2.2) (fun t ht => (arc.points t ht).2.2.2)
      arc.timeConvex.isPreconnected ha (localize a ⟨le_rfl,by linarith⟩)
  refine ⟨P,z,pos,per,same,isOpen_univ,convex_univ,mem_univ _,(same arc.origin).trans arc.mark,
    ?_,⟨0,mem_univ _,P,mem_univ _,pos.ne,by simpa using (per 0).symm⟩,fun t _ => point t⟩
  rw [arc.cover]
  apply Subset.antisymm
  · rintro _ ⟨t,ht,rfl⟩
    exact ⟨t,mem_univ _,same ht⟩
  · rintro _ ⟨t,_,rfl⟩
    exact ⟨_,inside (toIcoMod_mem_Ico pos a t),rfl⟩

end QSR.AxisData.MagneticArc
