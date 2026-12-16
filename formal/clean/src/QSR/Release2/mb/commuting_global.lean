import QSR.FromTarget
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A global autonomous flow for a smooth compactly supported Cartesian
field. Its group law holds at positive and negative times by ODE uniqueness. -/
noncomputable section
set_option autoImplicit false
namespace QSR.CommutingFlows
open QSR.LocalJet QSR.Target Set Filter Metric
open scoped Topology ContDiff Manifold NNReal

structure GlobalFlow (X : Field) where
  atTime : ℝ → V → V
  zero : ∀ x, atTime 0 x=x
  velocity : ∀ x t, HasDerivAt (fun s => atTime s x) (X (atTime t x)) t
  add : ∀ x t s, atTime t (atTime s x)=atTime (t+s) x

private theorem uniq {X : Field} {L : ℝ≥0} (lip : LipschitzWith L X) {f g : ℝ → V}
    {r : ℝ} (df : ∀ t,HasDerivAt f (X (f t)) t) (dg : ∀ t,HasDerivAt g (X (g t)) t)
    (same : f r=g r) : f=g :=
  ODE_solution_unique_univ (v:=fun _ => X) (s:=fun _ => univ) (fun _ => lip.lipschitzOnWith)
    (fun t => ⟨df t,mem_univ _⟩) (fun t => ⟨dg t,mem_univ _⟩) same

private theorem complete_solution {X : Field} {L : ℝ≥0} {C : ℝ} (lip : LipschitzWith L X)
    (cap : ∀ x, ‖X x‖≤C) (x : V) :
    ∃ γ : ℝ → V, γ 0=x ∧ ∀ t,HasDerivAt γ (X (γ t)) t := by
  have cp : 0≤C := (norm_nonneg _).trans (cap x)
  have localCurve (r : ℝ) : ∃ γ : ℝ → V, γ 0=x ∧
      ∀ t∈Ioo (-(|r|+1)) (|r|+1), HasDerivAt γ (X (γ t)) t := by
    let A := |r|+1
    have ap : 0<A := by dsimp only [A]; positivity
    have pl : IsPicardLindelof (fun _ => X) (-A) 0 A x L (C*A) C := by
      refine ⟨⟨by linarith,ap.le⟩,mul_nonneg cp ap.le,fun _ _ => lip.lipschitzOnWith,
        fun _ _ => continuousOn_const,fun _ _ y _ => cap y,?_⟩
      simp
    obtain ⟨γ,g0,gd⟩ := pl.exists_forall_hasDerivWithinAt_Icc_eq x
    exact ⟨γ,g0,fun t ht => (gd _ (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose γ g0 gd using localCurve
  have agree (r s t : ℝ) (tr : t∈Ioo (-(|r|+1)) (|r|+1)) (ts : t∈Ioo (-(|s|+1)) (|s|+1)) :
      γ r t=γ s t := by
    let k := min (|r|+1) (|s|+1)
    have pk : 0<k := lt_min (by positivity) (by positivity)
    have rs {t : ℝ} (ht : t∈Ioo (-k) k) : t∈Ioo (-(|r|+1)) (|r|+1) ∧ t∈Ioo (-(|s|+1)) (|s|+1) :=
      ⟨⟨(neg_le_neg (min_le_left ..)).trans_lt ht.1,ht.2.trans_le (min_le_left ..)⟩,
       ⟨(neg_le_neg (min_le_right ..)).trans_lt ht.1,ht.2.trans_le (min_le_right ..)⟩⟩
    apply ODE_solution_unique_of_mem_Ioo (v:=fun _ => X) (s:=fun _ => univ)
      (fun _ _ => lip.lipschitzOnWith) (show (0:ℝ)∈Ioo (-k) k from ⟨neg_lt_zero.mpr pk,pk⟩)
      (fun t ht => ⟨gd r t (rs ht).1,mem_univ _⟩) (fun t ht => ⟨gd s t (rs ht).2,mem_univ _⟩)
      ((g0 r).trans (g0 s).symm)
    exact ⟨by apply neg_lt.mp; exact lt_min (neg_lt.mp tr.1) (neg_lt.mp ts.1),lt_min tr.2 ts.2⟩
  let g := fun t => γ t t
  have interior (t : ℝ) : t∈Ioo (-(|t|+1)) (|t|+1) :=
    ⟨by linarith only [neg_abs_le t],(le_abs_self t).trans_lt (lt_add_one _)⟩
  refine ⟨g,g0 0,?_⟩
  intro t
  have germ : g =ᶠ[𝓝 t] γ t := by
    filter_upwards [isOpen_Ioo.mem_nhds (interior t)] with y hy
    exact agree y t y (interior y) hy
  exact (gd t t (interior t)).congr_of_eventuallyEq germ

theorem global_flow_compact {X : Field} (smooth : ContDiff ℝ ∞ X) (compact : HasCompactSupport X) :
    Nonempty (GlobalFlow X) := by
  obtain ⟨L,lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport compact smooth (by simp)
  obtain ⟨C,cap⟩ := compact.exists_bound_of_continuous smooth.continuous
  choose γ initial vel using complete_solution lip cap
  refine ⟨⟨fun t x => γ x t,initial,vel,?_⟩⟩
  intro x t s
  have deriv (r : ℝ) : HasDerivAt (fun q => γ x (q+s)) (X (γ x (r+s))) r := by
    exact HasDerivAt.comp_add_const r s (vel x (r+s))
  exact congrFun (uniq (r:=0) lip (vel (γ x s)) deriv (by simpa using initial (γ x s))) t

#print axioms global_flow_compact
end QSR.CommutingFlows
