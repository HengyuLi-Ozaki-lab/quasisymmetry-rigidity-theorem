import QSR.TokamakFlowTube
import QSR.TokamakFluxFront
import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.Analysis.NormedSpace.HomeomorphBall
import Mathlib.Topology.Connected.Clopen

/-! Connectivity of the physical region between the critical curve and the wall. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.TokamakTaylor QSR.VacuumRank Set Metric Filter Function
open scoped ContDiff Topology

private theorem punctured_label_disk {r : ℝ} (hr : 0 < r) :
    IsConnected (ball (0 : ℝ × ℝ) r \ {0}) := by
  let e : PartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) := PartialHomeomorph.univBall 0 r
  have src : ∀ x, x ∈ e.source := by simp [e]
  have tgt : e.target = ball 0 r := PartialHomeomorph.univBall_target _ hr
  have hdim : 1 < Module.finrank ℝ (ℝ × ℝ) := by simp [Module.finrank_prod]
  have pc := isConnected_compl_singleton_of_one_lt_rank (Module.one_lt_rank_of_one_lt_finrank hdim) (0 : ℝ × ℝ)
  have eqn : e '' ({0}ᶜ : Set (ℝ × ℝ)) = ball 0 r \ {0} := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨tgt ▸ e.map_source (src x),?_⟩
      intro eq
      change e x = 0 at eq
      have h0 : e x = e 0 := by simpa [e] using eq
      exact hx (e.injOn (src x) (src 0) h0)
    · rintro ⟨hy,h0⟩
      have ht : y ∈ e.target := tgt ▸ hy
      refine ⟨e.symm y,?_,e.right_inv ht⟩
      intro eq
      change e.symm y = 0 at eq
      exact h0 (by simpa [eq,e] using (e.right_inv ht).symm)
  rw [←eqn]
  exact pc.image _ (PartialHomeomorph.continuous_univBall _ _).continuousOn

/-- Reinsert a closed removed set into the side containing its punctured open
neighbourhood; connectedness of the original open set forbids a second side. -/
private theorem connected_diff_of_punctured_neighborhood {E : Type*} [TopologicalSpace E]
    {O A U : Set E} (conn : IsConnected O) (reg : IsOpen (O \ A))
    (op : IsOpen U) (inc : U ⊆ O) (cover : A ⊆ U) (tube : IsConnected (U \ A)) :
    IsConnected (O \ A) := by
  have incl : U \ A ⊆ O \ A := diff_subset_diff_left inc
  refine ⟨tube.nonempty.mono incl,isPreconnected_iff_subset_of_disjoint.mpr ?_⟩
  intro L R lo ro cv dis
  have td : (U \ A) ∩ (L ∩ R) = ∅ := subset_empty_iff.mp ((inter_subset_inter_left _ incl).trans dis.subset)
  have tubeSide := isPreconnected_iff_subset_of_disjoint.mp tube.2 L R lo ro (incl.trans cv) td
  have side (L R : Set E) (lo : IsOpen L) (ro : IsOpen R) (cv : O \ A ⊆ L ∪ R)
      (dis : (O \ A) ∩ (L ∩ R) = ∅) (ts : U \ A ⊆ L) : O \ A ⊆ L := by
    let X := (O \ A) ∩ L ∪ U
    let Y := (O \ A) ∩ R
    have ox : IsOpen X := (reg.inter lo).union op
    have oy : IsOpen Y := reg.inter ro
    have cxy : O ⊆ X ∪ Y := by
      intro x hx
      by_cases ha : x ∈ A
      · exact Or.inl (Or.inr (cover ha))
      · rcases cv ⟨hx,ha⟩ with hl|hr
        · exact Or.inl (Or.inl ⟨⟨hx,ha⟩,hl⟩)
        · exact Or.inr ⟨⟨hx,ha⟩,hr⟩
    have dxy : O ∩ (X ∩ Y) = ∅ := by
      apply subset_empty_iff.mp
      rintro x ⟨_,hx,hy⟩
      have hl : x ∈ L := hx.elim And.right (fun hu => ts ⟨hu,hy.1.2⟩)
      exact dis.subset ⟨hy.1,hl,hy.2⟩
    rcases isPreconnected_iff_subset_of_disjoint.mp conn.2 X Y ox oy cxy dxy with left|right
    · intro x hx
      exact (left hx.1).elim And.right (fun hu => ts ⟨hu,hx.2⟩)
    · obtain ⟨x,hx⟩ := tube.nonempty
      have hy := right (inc hx.1)
      exact (dis.subset ⟨hy.1,ts hx,hy.2⟩).elim
  rcases tubeSide with h|h
  · exact Or.inl (side L R lo ro cv dis h)
  · apply Or.inr
    exact side R L ro lo (by simpa [union_comm] using cv) (by simpa [inter_comm L R] using dis) h

/-- Every physical interior point off the critical axis belongs to one connected
regular region. All inputs are the original ones. The periodic generator tube
has a punctured two-dimensional label disk. Its embedding labels detect the axis. -/
theorem strongQS_regular_region_connected {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    IsConnected {x ∈ Ω | grad ψ x ≠ 0} := by
  obtain ⟨J,r,T,H, F, rp,_,_,_, patch,sm,labels,axis,_,chart⟩ :=
    strongQS_axis_regular_periodic_flow_tube ho he hq
  let A := {x ∈ closure Ω | grad ψ x = 0}
  have aimg : A = (fun t : ℝ => F (t,0)) '' J := axis
  let D := ball (0 : ℝ × ℝ) r
  have origin : 0 ∈ D := mem_ball_self rp
  let U := F '' (J ×ˢ D)
  have op : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨e,ef,hs,_⟩ := (chart q hq).2
    simpa only [ef] using e.image_mem_nhds hs ((patch.timeOpen.prod patch.labelsOpen).mem_nhds hq)
  have inc : U ⊆ Ω := by rintro _ ⟨q,hq,rfl⟩; exact patch.inside q hq
  have key {q : Cyl} (m : q ∈ J ×ˢ D) : F q ∈ A ↔ q.2 = 0 := by
    constructor
    · intro h
      rw [aimg] at h
      obtain ⟨t,ht,et⟩ := h
      have l := labels (t,0) ⟨ht,origin⟩
      simpa only [et,labels q m] using l
    · intro h
      rw [aimg]
      exact ⟨q.1,m.1,by rw [←h]⟩
  have cover : A ⊆ U := by
    intro x hx
    rw [aimg] at hx
    obtain ⟨t,ht,et⟩ := hx
    exact ⟨(t,0),⟨ht,origin⟩,et⟩
  have pimg : U \ A = F '' (J ×ˢ (D \ {0})) := by
    ext x
    constructor
    · rintro ⟨⟨q,hq,rfl⟩,no⟩
      exact ⟨q,⟨hq.1,hq.2,fun h => no ((key hq).mpr h)⟩,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      have m : q ∈ J ×ˢ D := ⟨hq.1,hq.2.1⟩
      exact ⟨⟨q,m,rfl⟩,fun h => hq.2.2 ((key m).mp h)⟩
  have tube : IsConnected (U \ A) := by
    rw [pimg]
    apply ((patch.timeConvex.isConnected ⟨0,patch.zeroMem⟩).prod (punctured_label_disk rp)).image
    exact sm.continuousOn.mono (prod_mono_right diff_subset)
  obtain ⟨γ,pa,inside,crit,_⟩ := hq.flux.axis
  have aset : A = range γ := by
    apply subset_antisymm
    · intro x hx; exact (crit _ hx.1).mp hx.2
    · intro x hx
      obtain ⟨t,rfl⟩ := hx
      have m := subset_closure (inside (mem_range_self t))
      exact ⟨m,(crit _ m).mpr (mem_range_self t)⟩
  have reg : IsOpen (Ω \ A) := ho.isOpen.sdiff (aset ▸ (compact_axis_range pa).isClosed)
  have same : {x ∈ Ω | grad ψ x ≠ 0} = Ω \ A := by
    ext x; constructor
    · rintro ⟨m,h⟩; exact ⟨m,fun e => h e.2⟩
    · rintro ⟨m,h⟩; exact ⟨m,fun e => h ⟨subset_closure m,e⟩⟩
  rw [same]
  exact connected_diff_of_punctured_neighborhood ho.isConnected reg op inc cover tube

#print axioms strongQS_regular_region_connected
end QSR.Target
