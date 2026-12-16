import QSR.Release2.front_coupling.marked_chart

/-! A sign chosen on an entire compact angular circle remains valid on one common
two-label neighborhood, with a quantitative nonzero period mean. -/
noncomputable section
namespace QSR.FrontInvariant
open QSR.TokamakTaylor QSR.CircleElimination Set Function Filter Metric MeasureTheory
open scoped Topology Interval

theorem uniform_signed_mean {k d : Cyl→ℝ} {R : ℝ} (pos : 0<R)
    (smooth : ∀ q∈Icc 0 1 ×ˢ ball (0:Plane) R, ContinuousAt k q ∧ ContinuousAt d q)
    (center : ∀ t∈Icc (0:ℝ) 1, k (t,0)≠0 ∧ d (t,0)=1) :
    ∃ b ε : ℝ, 0<b ∧ b≤R ∧ 0<ε ∧
      (∀ q∈Icc 0 1 ×ˢ ball (0:Plane) b, k q≠0 ∧ 0<d q) ∧
      ∀ w∈ball (0:Plane) b, ε≤|∫ t in (0:ℝ)..1, d (t,w)/k (t,w)| := by
  let A := fun q : Cyl => d q/k q
  let I := Icc (0:ℝ) 1
  have h0 : (0:ℝ)∈I := ⟨le_rfl,zero_le_one⟩
  have hw0 : (0:Plane)∈ball 0 R := mem_ball_self pos
  have ca (t : ℝ) (ht : t∈I) : ContinuousAt A (t,0) := by
    obtain ⟨ck,cd⟩ := smooth (t,0) ⟨ht,hw0⟩
    exact cd.div ck (center t ht).1
  have an (t : ℝ) (ht : t∈I) : A (t,0)≠0 := div_ne_zero (by rw [(center t ht).2]; exact one_ne_zero) (center t ht).1
  let s : ℝ := if 0 < A (0,0) then 1 else -1
  have orient : s=1 ∨ s= -1 := by simp only [s]; split <;> simp
  have orient0 : 0<s*A (0,0) := by
    by_cases h : 0<A (0,0)
    · simpa only [s,if_pos h,one_mul] using h
    · simpa only [s,if_neg h,neg_one_mul,neg_pos] using lt_of_le_of_ne (le_of_not_gt h) (an 0 h0)
  let f := fun t : ℝ => s*A (t,0)
  have sc : ContinuousOn f I := fun t ht => (continuousAt_const.mul ((ca t ht).comp (f:=fun x : ℝ => (x,(0:Plane)))
    (continuousAt_id.prodMk continuousAt_const))).continuousWithinAt
  have fp (t : ℝ) (ht : t∈I) : 0<f t := by
    by_contra! neg
    obtain ⟨v,hv,hz⟩ := isPreconnected_Icc.intermediate_value ht h0 sc (show (0:ℝ)∈Icc (f t) (f 0) from ⟨neg,orient0.le⟩)
    exact (mul_ne_zero (orient.elim (· ▸ one_ne_zero) (· ▸ neg_ne_zero.mpr one_ne_zero)) (an v hv)) hz
  obtain ⟨t,ht,minimal⟩ := isCompact_Icc.exists_isMinOn ⟨0,h0⟩ sc
  let ε := f t/2
  have ep : 0<ε := half_pos (fp t ht)
  have low (h : ℝ) (mem : h∈I) : ε<f h := (half_lt_self (fp t ht)).trans_le (minimal mem)
  let S := {q : Cyl | k q≠0 ∧ 0<d q ∧ ε<s*A q}
  have members : I ×ˢ ({0}:Set Plane) ⊆ interior S := by
    rintro ⟨t,w⟩ ⟨ht,hw⟩
    obtain rfl : w=0 := hw
    obtain ⟨ck,cd⟩ := smooth (t,0) ⟨ht,hw0⟩
    have dp : 0<d (t,0) := (center t ht).2.symm ▸ zero_lt_one
    have a := (continuousAt_const (y:=s)).mul (ca t ht)
    exact mem_interior_iff_mem_nhds.mpr ((ck.eventually_ne (center t ht).1).and
      ((cd.tendsto.eventually (Ioi_mem_nhds dp)).and (a.tendsto.eventually (Ioi_mem_nhds (low t ht)))))
  obtain ⟨U,V,_,vo,iu,iv,inc⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton isOpen_interior members
  obtain ⟨r,rp,small⟩ := Metric.mem_nhds_iff.mp (vo.mem_nhds (iv (mem_singleton 0)))
  let b := min r R
  have bp : 0<b := lt_min rp pos
  have vals {t : ℝ} (mt : t∈I) {w : Plane} (mw : w∈ball 0 b) : (t,w)∈S :=
    interior_subset (inc ⟨iu mt,small (ball_subset_ball (min_le_left r R) mw)⟩)
  refine ⟨b,ε,bp,min_le_right ..,ep,fun q hq => ⟨(vals hq.1 hq.2).1,(vals hq.1 hq.2).2.1⟩,?_⟩
  intro w hw
  have whole : ContinuousOn (fun t : ℝ => A (t,w)) I := by
    intro t ht
    obtain ⟨ck,cd⟩ := smooth (t,w) ⟨ht,ball_subset_ball (min_le_right r R) hw⟩
    exact ((cd.div ck (vals ht hw).1).comp (f:=fun x : ℝ => (x,w)) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have sci :=  (continuousOn_const (c:=s)).mul whole
  have bound := intervalIntegral.integral_mono_on (μ:=volume) (a:=(0:ℝ)) (b:=1) zero_le_one
    (f:=fun _ : ℝ => ε) (g:=fun t => s*A (t,w)) intervalIntegrable_const
    (sci.intervalIntegrable_of_Icc zero_le_one) (fun t ht => (vals ht hw).2.2.le)
  simp only [intervalIntegral.integral_const,sub_zero,one_smul,intervalIntegral.integral_const_mul] at bound
  change ε≤|∫ t in (0:ℝ)..1,A (t,w)|
  rcases orient with hp|hn
  · rw [hp,one_mul] at bound
    exact bound.trans (le_abs_self _)
  · rw [hn,neg_one_mul] at bound
    exact bound.trans (neg_le_abs _)

#print axioms uniform_signed_mean
end QSR.FrontInvariant
