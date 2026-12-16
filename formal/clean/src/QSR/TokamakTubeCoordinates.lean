import QSR.TokamakTaylorRows
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Separation.Hausdorff

/-! A single positive transverse radius for inverting physical labels along a
whole compact angular interval, including both ends of one lifted circuit. -/
noncomputable section
namespace QSR.TokamakTaylor
open Set Metric Filter Function
open scoped Topology ContDiff

/-- After subtracting their common axis values, the two magnetic labels must
vanish there. The derivative test is only imposed at the points of the axis. -/
theorem uniform_inverse_for_axis_labels {K : Set ℝ} (hc : IsCompact K)
    {labels : Cyl → ℝ × ℝ} {U : Set Cyl} (hu : IsOpen U)
    (hs : ContDiffOn ℝ ∞ labels U)
    (ax : ∀ t ∈ K, (t,0) ∈ U) (fixed : ∀ t ∈ K, labels (t,0) = 0)
    (rank : ∀ t ∈ K, IsUnit (fderiv ℝ (fun q : Cyl => (q.1, labels q)) (t,0))) :
    ∃ (O : Set Cyl) (I : Set ℝ) (ρ : ℝ) (G : Cyl → Cyl),
      IsOpen O ∧ O ⊆ U ∧ K ×ˢ ({0} : Set (ℝ × ℝ)) ⊆ O ∧ IsOpen I ∧ K ⊆ I ∧ 0 < ρ ∧
      ContDiffOn ℝ ∞ G (I ×ˢ ball 0 ρ) ∧ MapsTo G (I ×ˢ ball 0 ρ) O ∧
      (∀ y ∈ I ×ˢ ball 0 ρ, ((G y).1, labels (G y)) = y) ∧
      (∀ q ∈ O, G (q.1, labels q) = q) := by
  classical
  let F : Cyl → Cyl := fun q => (q.1, labels q)
  let A : Set Cyl := K ×ˢ {0}
  have compactA : IsCompact A := hc.prod isCompact_singleton
  have inside : A ⊆ U := by rintro ⟨s,w⟩ ⟨h,rfl⟩; exact ax s h
  have fixA : ∀ q ∈ A, F q = q := by
    rintro ⟨s,w⟩ ⟨h,rfl⟩
    exact Prod.ext rfl (fixed s h)
  have hf : ContDiffOn ℝ ∞ F U := contDiff_fst.contDiffOn.prodMk hs
  let W := interior {q ∈ U | IsUnit (fderiv ℝ F q)}
  have aw : A ⊆ W := by
    rintro ⟨s,w⟩ ⟨h,rfl⟩
    have nb := hu.mem_nhds (ax s h)
    have cont := ((hf.contDiffAt nb).fderiv_right (m := ∞) (by simp)).continuousAt
    exact mem_interior_iff_mem_nhds.mpr (inter_mem nb (cont (Units.isOpen.mem_nhds (rank s h))))
  have deriv (q : Cyl) (hq : q ∈ W) :
      ∃ e : Cyl ≃L[ℝ] Cyl, ContDiffAt ℝ ∞ F q ∧ HasFDerivAt F (e : Cyl →L[ℝ] Cyl) q := by
    obtain ⟨hqU,hL⟩ := interior_subset hq
    have cq := hf.contDiffAt (hu.mem_nhds hqU)
    refine ⟨ContinuousLinearEquiv.ofUnit hL.unit,cq,?_⟩
    convert (cq.differentiableAt (by simp)).hasFDerivAt using 1
  have localInj (q : Cyl) (hq : q ∈ A) : ∃ N ∈ 𝓝 q, InjOn F N := by
    obtain ⟨e,cq,dq⟩ := deriv q (aw hq)
    let P := cq.toPartialHomeomorph F dq (by simp)
    exact ⟨P.source, P.open_source.mem_nhds (cq.mem_toPartialHomeomorph_source dq (by simp)), P.injOn⟩
  have injA : InjOn F A := by
    intro q hq p hp eqn
    exact (fixA q hq).symm.trans (eqn.trans (fixA p hp))
  obtain ⟨N,hn,an,hinj⟩ := injA.exists_isOpen_superset compactA
    (fun q hq => (hf.contDiffAt (hu.mem_nhds (inside hq))).continuousAt) localInj
  let O := N ∩ W
  have op : IsOpen O := hn.inter isOpen_interior
  have ao : A ⊆ O := fun _ h => ⟨an h, aw h⟩
  have injO : InjOn F O := hinj.mono inter_subset_left
  let G := invFunOn F O
  have left : LeftInvOn G F O := injO.leftInvOn_invFunOn
  have imageOpen : IsOpen (F '' O) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨e,cq,dq⟩ := deriv q hq.2
    have sur := (cq.hasStrictFDerivAt' dq (by simp)).map_nhds_eq_of_equiv
    rw [← sur]
    exact Filter.image_mem_map (op.mem_nhds hq)
  have smoothInv : ContDiffOn ℝ ∞ G (F '' O) := by
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨e,cq,dq⟩ := deriv q hq.2
    have hn₁ : (1 : WithTop ℕ∞) ≤ ∞ := by simp
    have germ : G =ᶠ[𝓝 (F q)] cq.localInverse dq hn₁ :=
      (cq.hasStrictFDerivAt' dq hn₁).localInverse_unique
        (Filter.mem_of_superset (op.mem_nhds hq) fun y hy => left hy)
    exact ((cq.to_localInverse dq hn₁).congr_of_eventuallyEq germ).contDiffWithinAt
  have ai : A ⊆ F '' O := fun q hq => ⟨q,ao hq,fixA q hq⟩
  obtain ⟨I,D,hi,hd,ki,zd,idSub⟩ := generalized_tube_lemma hc isCompact_singleton imageOpen ai
  obtain ⟨ρ,hρ,bd⟩ := Metric.mem_nhds_iff.mp (hd.mem_nhds (zd (mem_singleton _)))
  have tube : I ×ˢ ball 0 ρ ⊆ F '' O := (Set.prod_mono_right bd).trans idSub
  refine ⟨O,I,ρ,G,op,fun q h => (interior_subset h.2).1,ao,hi,ki,hρ,
    smoothInv.mono tube,fun y hy => invFunOn_mem (tube hy),fun y hy => invFunOn_eq (tube hy),left⟩

#print axioms uniform_inverse_for_axis_labels
end QSR.TokamakTaylor
