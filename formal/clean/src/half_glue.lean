import borel_real

noncomputable section
namespace QSR.Whitney
open Filter Set
open scoped Topology ContDiff
private lemma fin_bound (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
private lemma fin_lt (n : ℕ) : (n : WithTop ℕ∞) < ∞ := WithTop.coe_lt_coe.mpr (ENat.coe_lt_top n)

/-- Extend a compatible derivative chain on the positive half-line across its endpoint. -/
theorem extend_right_chain (D : ℕ → ℝ → ℝ)
    (hc : ∀ n, ContinuousOn (D n) (Ici 0))
    (hd : ∀ n x, 0 < x → HasDerivAt (D n) (D (n+1) x) x) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ ∀ x, 0 ≤ x → G x = D 0 x := by
  obtain ⟨b,hb,hj⟩ := borel_real (fun n => D n 0)
  let V (n : ℕ) (x : ℝ) := if 0 ≤ x then D n x else iteratedDeriv n b x
  have cV (n : ℕ) : Continuous (V n) :=
    continuous_if_le continuous_const continuous_id (hc n)
      ((hb.continuous_iteratedDeriv n (fin_bound n)).continuousOn) (by
        intro x hx
        change (0:ℝ)=x at hx
        subst x
        exact (hj n).symm)
  have dVne (n : ℕ) (x : ℝ) (hx : x ≠ 0) : HasDerivAt (V n) (V (n+1) x) x := by
    rcases lt_or_gt_of_ne hx with hx|hx
    · have h := (hb.differentiable_iteratedDeriv n (fin_lt n) x).hasDerivAt
      rw [← iteratedDeriv_succ] at h
      have loc : V n =ᶠ[𝓝 x] iteratedDeriv n b := by
        filter_upwards [eventually_lt_nhds hx] with y hy
        simp [V,not_le_of_gt hy]
      exact (show V (n+1) x=iteratedDeriv (n+1) b x by simp [V,not_le_of_gt hx]) ▸
        h.congr_of_eventuallyEq loc
    · have loc : V n =ᶠ[𝓝 x] D n := by
        filter_upwards [eventually_gt_nhds hx] with y hy
        simp [V,hy.le]
      exact (show V (n+1) x=D (n+1) x by simp [V,hx.le]) ▸
        (hd n x hx).congr_of_eventuallyEq loc
  have dV (n : ℕ) (x : ℝ) : HasDerivAt (V n) (V (n+1) x) x := by
    by_cases hx : x=0
    · subst x
      exact hasDerivAt_of_hasDerivAt_of_ne (dVne n) (cV n).continuousAt (cV (n+1)).continuousAt
    · exact dVne n x hx
  have jets (n : ℕ) : iteratedDeriv n (V 0) = V n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ,ih]
      exact funext fun x => (dV n x).deriv
  refine ⟨V 0,contDiff_of_differentiable_iteratedDeriv (fun n _ => ?_),fun x hx => by simp [V,hx]⟩
  rw [jets]
  exact fun x => (dV n x).differentiableAt

/-- Replace a smooth odd germ by a globally smooth odd function without changing the germ. -/
theorem smooth_odd_representative (m : ℝ → ℝ)
    (hm : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ m x)
    (ho : ∀ᶠ x in 𝓝 0, m (-x) = -m x) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, f (-x) = -f x) ∧ f =ᶠ[𝓝 0] m := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hm
  let β : ContDiffBump (0:ℝ) := ⟨r/4,r/2,by positivity,by linarith⟩
  let v : ℝ → ℝ := fun x => β x * m x
  have hv : ContDiff ℝ ∞ v := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases hx : dist x 0 < r
    · exact β.contDiffAt.mul (hball (Metric.mem_ball.mpr hx))
    · have hstrict : r/2 < dist x 0 := by linarith [le_of_not_gt hx]
      apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      have near : ∀ᶠ y : ℝ in 𝓝 x, r/2 < dist y 0 :=
        (continuous_const.continuousAt.eventually_lt (continuous_id.dist continuous_const).continuousAt hstrict)
      filter_upwards [near] with y hy
      simp [v,β.zero_of_le_dist (show β.rOut ≤ dist y 0 from hy.le)]
  have vloc : v =ᶠ[𝓝 0] m := by
    filter_upwards [β.eventuallyEq_one] with x hx
    simp [v,show β x=1 from hx]
  refine ⟨fun x => (v x-v (-x))/2,(hv.sub (hv.comp contDiff_id.neg)).div_const _,?_,?_⟩
  · intro x
    simp
    ring
  · have nl : (fun x => v (-x)) =ᶠ[𝓝 0] (fun x => m (-x)) :=
      vloc.comp_tendsto (by simpa using (continuous_neg.tendsto (0:ℝ)))
    filter_upwards [vloc,nl,ho] with x h1 h2 h3
    change v (-x)=m (-x) at h2
    rw [h1,h2,h3]
    ring

#print axioms extend_right_chain
#print axioms smooth_odd_representative
end QSR.Whitney
