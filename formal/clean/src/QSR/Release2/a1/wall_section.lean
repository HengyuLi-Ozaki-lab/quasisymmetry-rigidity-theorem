import QSR.TokamakFluxFront
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
namespace QSR.Target
open QSR.LocalJet Set Filter
open scoped Topology ContDiff

private theorem common_direction (L M : V →L[ℝ] ℝ) (l : L ≠ 0) (m : M ≠ 0) :
    ∃ v : V, L v < 0 ∧ M v ≠ 0 := by
  have one (T : V →L[ℝ] ℝ) (h : T ≠ 0) : ∃ u, T u ≠ 0 := by
    by_contra! z
    exact h (ContinuousLinearMap.ext z)
  obtain ⟨u,hu⟩ := one L l
  obtain ⟨v,hv⟩ := one M m
  have both : ∃ w, L w ≠ 0 ∧ M w ≠ 0 := by
    by_cases h : M u = 0
    · by_cases g : L v = 0
      · exact ⟨u+v,by simpa [g] using hu,by simpa [h] using hv⟩
      · exact ⟨v,g,hv⟩
    · exact ⟨u,hu,h⟩
  obtain ⟨w,left,right⟩ := both
  rcases lt_or_gt_of_ne left with h|h
  · exact ⟨w,h,right⟩
  · exact ⟨-w,by simpa using neg_lt_zero.mpr h,by simpa using right⟩

/-- At a regular wall point a line transverse to the physical wall and the
flux gives a single smooth scalar representative on both sides of the endpoint.
Only the values on the physical side need to be sampled. -/
theorem regular_wall_profile_local {Ω : Set V} {B : Field} {p ψ g : Scalar}
    (ho : Domain Ω) (hf : Flux Ω B p ψ) {x : V} (hx : x ∈ frontier Ω)
    (reg : grad ψ x ≠ 0) (sm : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) :
    ∃ G : ℝ → ℝ, (∀ᶠ s in 𝓝 (ψ x), ContDiffAt ℝ ∞ G s) ∧
      ∀ᶠ s in 𝓝 (ψ x), ∀ y ∈ Ω, ψ y = s → ∃ z ∈ Ω, ψ z = s ∧ G s = g z := by
  obtain ⟨ρ,hρ,dr,W,wop,xw,ρs,side⟩ := ho.boundary x hx
  have dp : fderiv ℝ ψ x ≠ 0 := by
    intro z; apply reg; funext i; simp [grad,z]
  obtain ⟨v,neg,nz⟩ := common_direction _ _ dr dp
  let line := fun t : ℝ => x+t • v
  have line0 : line 0 = x := by simp [line]
  have ls : ContDiff ℝ ∞ line := contDiff_const.add (contDiff_id.smul contDiff_const)
  have ld : HasDerivAt line v 0 := by simpa [line] using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add x)
  have ltend : Tendsto line (𝓝 0) (𝓝 x) := line0 ▸ ls.continuous.continuousAt
  obtain ⟨U,op,sub,ps⟩ := hf.smoothFlux
  have psn : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ ψ z := by
    filter_upwards [op.mem_nhds (sub hx.1)] with z hz using ps.contDiffAt (op.mem_nhds hz)
  let f := ψ ∘ line
  have f0 : f 0 = ψ x := congrArg ψ line0
  have fs : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ f t := by
    filter_upwards [ltend.eventually psn] with t h using h.comp t ls.contDiffAt
  have df : HasDerivAt f (fderiv ℝ ψ x v) 0 := by
    have dd := ((line0.symm ▸ psn.self_of_nhds).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 ld
    simpa only [line0] using dd
  have rd : HasDerivAt (ρ ∘ line) (fderiv ℝ ρ x v) 0 := by
    have dd := ((line0.symm ▸ ρs.contDiffAt (wop.mem_nhds xw)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 ld
    simpa only [line0] using dd
  have left : ∀ᶠ t in 𝓝 0, 0 < t → line t ∈ Ω := by
    apply eventually_nhdsWithin_iff.mp
    filter_upwards [rd.tendsto_slope_zero_right.eventually_lt_const neg,
      mem_nhdsWithin_of_mem_nhds (ltend.eventually (wop.mem_nhds xw)), self_mem_nhdsWithin] with t d h ht
    have pos : 0 < t := ht
    simp only [zero_add,Function.comp_apply,line0,hρ,sub_zero,smul_eq_mul] at d
    apply (side _ h).2
    by_contra! nonneg
    exact (not_lt_of_ge (mul_nonneg (inv_pos.mpr pos).le nonneg)) d
  have eD := df.hasFDerivAt_equiv nz
  have one : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  let e := fs.self_of_nhds.toPartialHomeomorph f eD one
  have src : (0:ℝ) ∈ e.source := fs.self_of_nhds.mem_toPartialHomeomorph_source eD one
  have tar : f 0 ∈ e.target := e.map_source src
  have inv0 : e.symm (f 0) = 0 := e.left_inv src
  have invt : Tendsto e.symm (𝓝 (f 0)) (𝓝 0) :=
    by simpa only [inv0] using (e.continuousAt_symm tar).tendsto
  have dcont : ContinuousAt (deriv f) 0 := by
    exact ((fs.self_of_nhds.fderiv_right (m:=0) (by simp)).clm_apply (contDiffAt_const (c:=(1:ℝ)))).continuousAt
  have nonzero : ∀ᶠ r in 𝓝 0, deriv f r ≠ 0 := dcont.eventually_ne (df.deriv.trans_ne nz)
  let G := g ∘ line ∘ e.symm
  refine ⟨G,?_,?_⟩
  · rw [←f0]
    filter_upwards [invt.eventually fs,invt.eventually nonzero,invt.eventually (ltend.eventually sm),
      e.open_target.mem_nhds tar] with s h ds hs mem
    have iv : ContDiffAt ℝ ∞ e.symm s := e.contDiffAt_symm mem
      ((h.differentiableAt one).hasDerivAt.hasFDerivAt_equiv ds) h
    exact hs.comp s (ls.contDiffAt.comp s iv)
  · have early : ∀ᶠ t in 𝓝 0, t ∈ e.source ∧ (0<t → line t∈Ω) ∧ ContinuousAt f t := by
      filter_upwards [e.open_source.mem_nhds src,left,fs] with t e' l h using ⟨e',l,h.continuousAt⟩
    obtain ⟨ε,ep,ball⟩ := Metric.eventually_nhds_iff.mp early
    let t := ε/2
    have tp : 0<t := half_pos ep
    have good (r : ℝ) (hr : r∈Icc 0 t) : r ∈ e.source ∧ (0<r → line r∈Ω) ∧ ContinuousAt f r := by
      apply ball
      rw [Real.dist_eq,sub_zero,abs_of_nonneg hr.1]
      exact hr.2.trans_lt (half_lt_self ep)
    have it := (good t ⟨tp.le,le_rfl⟩).2.1 tp
    obtain ⟨a,b,ab,ends⟩ := tokamak_flux_endpoints ho hf
    have xb : ψ x=b := (ends x hx.1).2.1.mpr hx
    have interior_ne (y : V) (hy : y∈Ω) : ψ y ≠ b := fun eqn =>
      ((ends y (subset_closure hy)).2.1.mp eqn).2 (by simpa only [ho.isOpen.interior_eq] using hy)
    have distinct : f t ≠ ψ x := xb ▸ interior_ne _ it
    have distpos : 0 < |f t-ψ x| := abs_pos.mpr (sub_ne_zero.mpr distinct)
    filter_upwards [Metric.ball_mem_nhds (ψ x) distpos] with s hs
    intro y hy eqy
    have yd := (ends y (subset_closure hy)).2.2
    have td := (ends (line t) (subset_closure it)).2.2
    have between : s ∈ uIcc (f 0) (f t) := by
      change dist s (ψ x) < |f t-ψ x| at hs
      rw [Real.dist_eq,xb] at hs
      rw [f0,xb]
      change f t ∈ uIcc a b at td
      rw [eqy] at yd
      rcases lt_or_gt_of_ne ab with h|h
      · rw [uIcc_of_le h.le] at td yd
        rw [uIcc_comm,uIcc_of_le td.2,abs_of_nonpos (sub_nonpos.mpr yd.2),abs_of_nonpos (sub_nonpos.mpr td.2)] at *
        exact ⟨by linarith,yd.2⟩
      · rw [uIcc_of_ge h.le] at td yd
        rw [uIcc_of_le td.1]
        rw [abs_of_nonneg (sub_nonneg.mpr yd.1),abs_of_nonneg (sub_nonneg.mpr td.1)] at hs
        exact ⟨yd.1,by linarith⟩
    have continuous : ContinuousOn f (uIcc 0 t) := by
      rw [uIcc_of_le tp.le]
      exact fun r hr => (good r hr).2.2.continuousWithinAt
    obtain ⟨r,rr,hit⟩ := intermediate_value_uIcc continuous between
    rw [uIcc_of_le tp.le] at rr
    have rn : 0<r := lt_of_le_of_ne rr.1 (by rintro rfl; exact interior_ne y hy (eqy.trans (hit.symm.trans (f0.trans xb))))
    exact ⟨line r,(good r rr).2.1 rn,hit,by
      change g (line (e.symm s)) = g (line r)
      rw [←hit,show e.symm (f r)=r from e.left_inv (good r rr).1]⟩
end QSR.Target
#print axioms QSR.Target.regular_wall_profile_local
