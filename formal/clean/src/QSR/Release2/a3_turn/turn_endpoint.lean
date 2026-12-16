import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! On a finite physical arc the normal derivative needs a lower bound only
near its value of F at one stationary endpoint. Either time direction works. -/
noncomputable section
namespace QSR.FrontCramer.Turn
open Set Filter Metric
open scoped Topology

private theorem segment_inside (a b : ℝ) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    a+t*(b-a)∈uIcc a b := by
  rcases le_total a b with h|h
  · rw [uIcc_of_le h]
    exact ⟨by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr h)],
      by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)]⟩
  · rw [uIcc_of_ge h]
    exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)],
      by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr h)]⟩

/-- A two component Gronwall argument for a finite unoriented time segment. -/
private theorem arc_unique {a b h J : ℝ} {F v E : ℝ→ℝ} (jn : 0≤J)
    (df : ∀ t∈uIcc a b,HasDerivAt F (h*v t) t)
    (dv : ∀ t∈uIcc a b,HasDerivAt v (h*E t) t)
    (start : v a=0) (bound : ∀ t∈uIcc a b,|E t|≤J*(|v t|+|F t-F a|)) : F b=F a := by
  let s := fun t : ℝ => a+t*(b-a)
  let W := fun t : ℝ => (F (s t)-F a,v (s t))
  let D := fun t : ℝ => (h*v (s t)*(b-a),h*E (s t)*(b-a))
  have d (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt W (D t) t := by
    have st : s t∈uIcc a b := segment_inside a b ht
    have dt : HasDerivAt s (b-a) t := by simpa [s] using (((hasDerivAt_id t).mul_const (b-a)).const_add a)
    exact (((df _ st).comp t dt).sub_const (F a)).prodMk ((dv _ st).comp t dt)
  let K := (1+2*J)*|h| *|b-a|
  have dn (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ‖D t‖≤K*‖W t‖ := by
    let v₁ := |v (s t)|
    let v₀ := |F (s t)-F a|
    have mass : ‖W t‖=max v₀ v₁ := rfl
    have b₀ : v₀≤‖W t‖ := mass ▸ le_max_left .. 
    have b₁ : v₁≤‖W t‖ := mass ▸ le_max_right ..
    have e := bound (s t) (segment_inside a b ht)
    change |E (s t)|≤J*(v₁+v₀) at e
    have large : 0≤2*J*‖W t‖ := by positivity
    have e' : |E (s t)| ≤ (1+2*J)*‖W t‖ := by
      nlinarith only [e,norm_nonneg (W t),mul_le_mul_of_nonneg_left (add_le_add b₁ b₀) jn]
    have v' : |v (s t)|≤(1+2*J)*‖W t‖ := by change v₁≤_;nlinarith only [b₁,large]
    have scale (q : ℝ) (hq : |q|≤(1+2*J)*‖W t‖) : |h*q*(b-a)|≤K*‖W t‖ := by
      rw [abs_mul,abs_mul];dsimp only [K]
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (abs_nonneg h)) (abs_nonneg (b-a))]
    exact max_le (scale _ v') (scale _ e')
  have startNorm : ‖W 0‖≤0 := by simp [W,s,start]
  have est := norm_le_gronwallBound_of_norm_deriv_right_le (δ:=0) (ε:=0) (K:=K)
    (a:=0) (b:=1) (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    (fun t ht => (d t (Ico_subset_Icc_self ht)).hasDerivWithinAt) startNorm
    (fun t ht => by simpa only [add_zero] using dn t (Ico_subset_Icc_self ht))
    1 (right_mem_Icc.mpr zero_le_one)
  rw [gronwallBound_ε0_δ0] at est
  have first := congrArg Prod.fst (norm_le_zero_iff.mp est)
  exact sub_eq_zero.mp (by simpa [W,s] using first)

/-- The denominator is the divided physical determinant G E − v Q. In the
first transverse order case G may vanish elsewhere on the same surface. -/
theorem endpoint_small {a b h : ℝ} {F v E G Q : ℝ→ℝ}
    (df : ∀ t∈uIcc a b,HasDerivAt F (h*v t) t)
    (dv : ∀ t∈uIcc a b,HasDerivAt v (h*E t) t) (start : v a=0) (distinct : F b≠F a)
    {δ η H ε : ℝ} (dp : 0<δ) (ep : 0<η) (hn : 0≤H) (tol : 0<ε)
    (region : ∀ t∈uIcc a b,|F t-F a|<δ → η≤|G t|)
    (sizes : ∀ t∈uIcc a b,|E t|≤H ∧ |Q t|≤H) :
    ∃ t∈uIcc a b,let D := G t*E t-v t*Q t
      D≠0 ∧ |v t/D|<ε := by
  by_contra! fail
  let J := (1/ε+H)/η+H/δ
  have jp : 0≤J := by dsimp [J];positivity
  apply distinct (arc_unique jp df dv start _)
  intro t ht
  let D := G t*E t-v t*Q t
  have d : |D|≤|v t|/ε := by
    by_cases z : D=0
    · rw [z,abs_zero];exact div_nonneg (abs_nonneg _) tol.le
    · have no : ε≤|v t/D| := le_of_not_gt (fun lt => fail t ht ⟨z,lt⟩)
      rw [abs_div,le_div_iff₀ (abs_pos.mpr z)] at no
      exact (le_div_iff₀ tol).mpr (by linarith)
  by_cases near : |F t-F a|<δ
  · have tri : |G t| *|E t|≤|D|+|v t| *|Q t| := by
      rw [←abs_mul,←abs_mul,show G t*E t=D+v t*Q t by dsimp [D];ring]
      exact abs_add_le .. 
    have m := mul_le_mul_of_nonneg_right (region t ht near) (abs_nonneg (E t))
    have cost := mul_le_mul_of_nonneg_left (sizes t ht).2 (abs_nonneg (v t))
    have n : |E t| ≤ ((1/ε+H)*|v t|)/η := (le_div_iff₀ ep).mpr (by
      simp only [div_eq_mul_inv,one_mul] at d ⊢
      nlinarith only [tri,m,d,cost])
    have comb : ((1/ε+H)*|v t|)/η=(1/ε+H)/η*|v t| := by ring
    rw [comb] at n
    have cap : (1/ε+H)/η≤J := by dsimp [J];linarith [div_nonneg hn dp.le]
    exact n.trans ((mul_le_mul_of_nonneg_right cap (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) jp))
  · have m := mul_le_mul_of_nonneg_left (le_of_not_gt near) (div_nonneg hn dp.le)
    rw [div_mul_cancel₀ _ dp.ne'] at m
    have cap : H/δ≤J := by dsimp [J];linarith [show 0≤(1/ε+H)/η by positivity]
    exact (sizes t ht).1.trans (m.trans ((mul_le_mul_of_nonneg_right cap (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) jp)))

#print axioms endpoint_small
end QSR.FrontCramer.Turn
