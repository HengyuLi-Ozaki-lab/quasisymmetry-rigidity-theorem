import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! The squared distance to the closed bad set need not be differentiable.
A fixed nearest point gives a smooth upper support at each time. -/
noncomputable section
namespace QSR.FrontPropagation
open Set Metric Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- An integral arc cannot leave a closed set when its field is tangent to
every nearest-point normal and the field increments on these pairs are bounded.
The bound and tangency are only needed along the arc. -/
theorem integral_arc_in_closed_of_normal
    {S : Set E} (closed : IsClosed S) {X : E → E} {γ : ℝ → E} {a b L : ℝ}
    (start : γ a ∈ S) (cont : ContinuousOn γ (Icc a b))
    (vel : ∀ t ∈ Ico a b, HasDerivAt γ (X (γ t)) t)
    (tangent : ∀ t ∈ Ico a b, ∀ y ∈ S, infDist (γ t) S = dist (γ t) y →
      ⟪γ t-y, X y⟫_ℝ = 0)
    (increment : ∀ t ∈ Ico a b, ∀ y ∈ S, infDist (γ t) S = dist (γ t) y →
      ‖X (γ t)-X y‖ ≤ L * ‖γ t-y‖) :
    ∀ t ∈ Icc a b, γ t ∈ S := by
  let f := fun t => infDist (γ t) S ^ 2
  have hne : S.Nonempty := ⟨γ a,start⟩
  have fcont : ContinuousOn f (Icc a b) :=
    ((continuous_infDist_pt S).comp_continuousOn cont).pow 2
  have slopes (t : ℝ) (ht : t ∈ Ico a b) (r : ℝ) (hr : 2*L*f t < r) :
      ∃ᶠ s in 𝓝[>] t, (s-t)⁻¹*(f s-f t)<r := by
    obtain ⟨y,hy,nearest⟩ := closed.exists_infDist_eq_dist hne (γ t)
    have touch : f t = ‖γ t-y‖^2 := by simp only [f,nearest,dist_eq_norm]
    have above (s : ℝ) : f s ≤ ‖γ s-y‖^2 := by
      have h := infDist_le_dist_of_mem (x:=γ s) hy
      rw [dist_eq_norm] at h
      exact pow_le_pow_left₀ infDist_nonneg h 2
    have slope_bound : 2*⟪γ t-y,X (γ t)⟫_ℝ ≤ 2*L*f t := by
      have h0 := tangent t ht y hy nearest
      have h1 := real_inner_le_norm (γ t-y) (X (γ t)-X y)
      rw [inner_sub_right,h0,sub_zero] at h1
      have h2 := mul_le_mul_of_nonneg_left (increment t ht y hy nearest) (norm_nonneg (γ t-y))
      rw [touch]
      nlinarith [h1.trans h2]
    have support := ((vel t ht).sub_const y).norm_sq.hasDerivWithinAt.liminf_right_slope_le
      (slope_bound.trans_lt hr)
    exact (support.and_eventually self_mem_nhdsWithin).mono fun s ⟨hs,st⟩ =>
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub (above s) touch.ge)
        (inv_nonneg.mpr (sub_nonneg.mpr (le_of_lt (show t<s from st))))) hs
  have h := le_gronwallBound_of_liminf_deriv_right_le (f':=fun t => 2*L*f t)
    (K:=2*L) (ε:=0) (δ:=0) fcont slopes (by simp [f,infDist_zero_of_mem start])
    (fun _ _ => le_rfl.trans (by simp))
  intro t ht
  have zero := h t ht
  rw [gronwallBound_ε0_δ0] at zero
  apply closed.closure_eq ▸ (mem_closure_iff_infDist_zero hne).mpr ?_
  change infDist (γ t) S ^ 2 ≤ 0 at zero
  nlinarith [sq_nonneg (infDist (γ t) S)]

/-- Local noncharacteristic continuation across interior balls prevents
an integral curve from exiting the closed bad set. The balls and Lipschitz
bounds only have to be available near points of the curve in the open patch. -/
theorem integral_arc_in_closed_of_ball_crossing
    {S U : Set E} (closed : IsClosed S) (op : IsOpen U)
    {X : E → E} {γ : ℝ → E} {a b : ℝ}
    (cont : ContinuousOn γ (Icc a b)) (inside : MapsTo γ (Icc a b) U)
    (vel : ∀ t ∈ Ico a b, HasDerivAt γ (X (γ t)) t)
    (lip : ∀ x∈U, ∃ k : NNReal, ∃ V ∈ 𝓝 x, LipschitzOnWith k X V)
    (crossing : ∀ y∈U, ∀ o : E, ball o (dist o y) ⊆ Sᶜ →
      ⟪o-y,X y⟫_ℝ ≠ 0 → y∉S)
    (start : γ a ∈ S) : ∀ t ∈ Icc a b, γ t ∈ S := by
  have closedTimes : IsClosed ((γ ⁻¹' S) ∩ Icc a b) := by
    rw [inter_comm]
    exact cont.preimage_isClosed_of_isClosed isClosed_Icc closed
  apply closedTimes.Icc_subset_of_forall_mem_nhdsWithin start
  rintro t ⟨htS,ht⟩
  have here := inside (Ico_subset_Icc_self ht)
  obtain ⟨k,V,Vmem,kLip⟩ := lip _ here
  obtain ⟨r,rp,small⟩ := Metric.mem_nhds_iff.mp (inter_mem Vmem (op.mem_nhds here))
  have time := (vel t ht).continuousAt.preimage_mem_nhds (ball_mem_nhds (γ t) (show 0<r/2 by linarith))
  obtain ⟨ε,ep,tube⟩ := Metric.mem_nhds_iff.mp time
  let e := min (ε/2) ((b-t)/2)
  have epos : 0<e := lt_min (by linarith) (by linarith [ht.2])
  have eε : e<ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have eb : t+e≤b := by dsimp [e]; linarith [min_le_right (ε/2) ((b-t)/2),ht.2]
  have sub : Icc t (t+e) ⊆ Icc a b := Icc_subset_Icc ht.1 eb
  have ico : Ico t (t+e) ⊆ Ico a b := Ico_subset_Ico ht.1 eb
  have loc (s : ℝ) (hs : s∈Ico t (t+e)) :
      γ s∈ball (γ t) (r/2) := by
    apply tube
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hs.1)]
    linarith [hs.2]
  have both (s : ℝ) (hs : s∈Ico t (t+e)) (y : E) (nearest : infDist (γ s) S=dist (γ s) y) :
      γ s ∈ V ∧ y∈V ∧ y∈U := by
    have ds : dist (γ s) (γ t)<r/2 := loc s hs
    have dy : dist (γ s) y ≤ dist (γ s) (γ t) := nearest ▸ infDist_le_dist_of_mem htS
    have yt : y∈ball (γ t) r := by
      rw [mem_ball]
      nlinarith [dist_triangle_left y (γ t) (γ s),dist_comm y (γ s),dist_comm (γ t) (γ s)]
    exact ⟨(small (show γ s∈ball (γ t) r from ds.trans (by linarith))).1,small yt⟩
  have stay := integral_arc_in_closed_of_normal (X:=X) (γ:=γ) (a:=t) (b:=t+e)
    (L:=(k:ℝ)) closed htS (cont.mono sub) (fun s hs => vel s (ico hs))
    (fun s hs y hy nearest => by
      by_contra nz
      apply crossing y (both s hs y nearest).2.2 (γ s) _ nz hy
      intro w hw hwS
      have h := infDist_le_dist_of_mem (x:=γ s) hwS
      rw [nearest,dist_comm (γ s) w] at h
      exact (not_lt_of_ge h) hw)
    (fun s hs y _ nearest => by
      obtain ⟨vs,vy,_⟩ := both s hs y nearest
      simpa only [dist_eq_norm] using kLip.dist_le_mul (γ s) vs y vy)
  filter_upwards [Ioc_mem_nhdsGT (show t<t+e by linarith)] with s hs
  exact stay s ⟨hs.1.le,hs.2⟩

#print axioms integral_arc_in_closed_of_normal
#print axioms integral_arc_in_closed_of_ball_crossing
end QSR.FrontPropagation
