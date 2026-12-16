import DCBox
noncomputable section
namespace QSR.DC
open QSR.FrontCarleman QSR.FrontCarleman.Smooth QSR.LocalJet
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 1500000

def price (_B C e : ℝ) := 10240*C/e^2 + 2048*e^2
def cost (B C e : ℝ) := price B C e + (2+36*B*price B C e)

theorem absorb {x y g s B C t e h : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (hb : 0 ≤ B)
    (hc : 0 < C) (ht : 1 ≤ t) (he : 0 < e) (sc : h*t=e) (sm : 36864*e^2*B ≤ 1)
    (raw : t^3*y ≤ C*(640*s/h^2))
    (undo : x ≤ 8*y+512*h^2*g) (gr : g ≤ 2*s+36*t^2*B*x) :
    t*x ≤ cost B C e*s ∧ g ≤ t*cost B C e*s := by
  have tp : 0 < t := by linarith
  have hp : 0 < h := pos_of_mul_pos_left (sc.symm ▸ he) tp.le
  have id1 : h^2*t^2=e^2 := by rw [← mul_pow,sc]
  have id2 : h^2*t ≤ e^2 := by
    rw [← id1]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg h)
  have half : 18432*e^2*B*x ≤ x/2 := by nlinarith only [mul_le_mul_of_nonneg_right sm hx]
  have l : x ≤ 16*y+2048*h^2*s := by
    rw [← id1] at half
    nlinarith only [half,undo,mul_le_mul_of_nonneg_left gr (sq_nonneg h)]
  have b : t*y ≤ 640*C*s/e^2 := by
    apply (le_div_iff₀ (by positivity : 0<e^2)).mpr
    rw [← id1]
    rw [← mul_div_assoc] at raw
    nlinarith only [(le_div_iff₀ (by positivity : 0<h^2)).mp raw]
  have u : t*x ≤ price B C e*s := by
    unfold price
    rw [add_mul,div_mul_eq_mul_div]
    rw [div_eq_mul_inv] at b
    rw [div_eq_mul_inv]
    nlinarith only [b,mul_le_mul_of_nonneg_left l tp.le,mul_le_mul_of_nonneg_right id2 hs]
  have pp : 0 ≤ price B C e := by unfold price; positivity
  have d : g ≤ t*(2+36*B*price B C e)*s := by
    nlinarith only [gr,mul_le_mul_of_nonneg_right ht hs,
      mul_le_mul_of_nonneg_left u (mul_nonneg tp.le hb)]
  unfold cost
  exact ⟨u.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hs),
    d.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left pp) tp.le) hs)⟩

variable {K O : Set V} {p f : Smooth} {C T : ℝ}

def LaplaceBound (p : Smooth) (O : Set V) (C T : ℝ) : Prop :=
  ∀ (f : Smooth), CS f → Small O f → ∀ t ≥ T, t^3*mass t p f ≤ C*mass t p (lap f)

def DivergenceBound (p : Smooth) (K : Set V) (C T : ℝ) : Prop :=
  ∀ (f : Smooth) (F : Triple), Small K f → (∀ i, Small K (F i)) → Poisson f F →
    ∀ t ≥ T, t*mass t p f ≤ C*sumMass t p F ∧
      sumMass t p (fun i => D i f) ≤ t*C*sumMass t p F

theorem scales (p : Smooth) (k : IsCompact K) (op : IsOpen O) (inc : K ⊆ O) :
    ∃ B e : ℝ, 0 ≤ B ∧ 0 < e ∧ 36864*e^2*B ≤ 1 ∧
      (∀ x ∈ K, ∀ i, (D i p x)^2 ≤ B) ∧ ∀ t : ℝ, 1 ≤ t →
        cthickening (3*(e/t)) K ⊆ O ∧ Stable t (e/t) p (cthickening (3*(e/t)) K) := by
  obtain ⟨r,hr,s⟩ := k.exists_cthickening_subset_open op inc
  obtain ⟨R,bR⟩ := (k.cthickening (r:=r)).isBounded.subset_ball (0:V)
  have inside : K ⊆ ball (0:V) R := fun x hx => bR (mem_cthickening_of_dist_le x x r K hx
    (by simp [hr.le]))
  have comp := isCompact_closedBall (0:V) (R+1)
  have ct := (p.regular.fderiv_right (m:=∞) (by simp)).continuous
  obtain ⟨L,bd⟩ := comp.exists_bound_of_continuousOn ct.continuousOn
  let M := max 1 L
  have mp : 0 < M := lt_max_of_lt_left zero_lt_one
  have bound (x : V) (hx : x ∈ closedBall (0:V) (R+1)) : ‖fderiv ℝ p.value x‖ ≤ M :=
    (bd x hx).trans (le_max_right _ _)
  let e := min (min (r/3) 1) (1/(256*M))
  have ep : 0 < e := by unfold e; positivity
  have small : e*M ≤ 1/256 := by
    have w := (le_div_iff₀ (by positivity : 0 < 256*M)).mp (show e ≤ 1/(256*M) from min_le_right _ _)
    linarith
  refine ⟨M^2,e,sq_nonneg _,ep,?_,?_,?_⟩
  · nlinarith only [pow_le_pow_left₀ (mul_nonneg ep.le mp.le) small 2]
  · intro x hx i
    have m : x ∈ closedBall (0:V) (R+1) := closedBall_subset_closedBall (by linarith : R ≤ R+1)
      (ball_subset_closedBall (inside hx))
    have l := (fderiv ℝ p.value x).le_opNorm (basisVec i)
    simp only [basisVec,Pi.norm_single,norm_one,mul_one] at l
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (l.trans (bound x m)) 2
  intro t ht
  have tp : 0 < t := by linarith
  have eh := div_le_self ep.le ht
  have er : e ≤ r/3 := (min_le_left _ _).trans (min_le_left _ _)
  have e1 : e ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have sub := cthickening_mono (show 3*(e/t) ≤ r by linarith) K
  refine ⟨sub.trans s,?_⟩
  intro x y hy d
  have yr := mem_ball.mp (bR (sub hy))
  have ym : y ∈ closedBall (0:V) (R+1) := mem_closedBall.mpr (by linarith)
  have xm : x ∈ closedBall (0:V) (R+1) := mem_closedBall.mpr (by linarith [dist_triangle x y 0])
  have diff := (convex_closedBall (0:V) (R+1)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => p.regular.differentiable (by simp) z) bound ym xm
  rw [Real.norm_eq_abs,← dist_eq_norm] at diff
  have v := (le_abs_self _).trans (diff.trans (mul_le_mul_of_nonneg_left d mp.le))
  have u := mul_le_mul_of_nonneg_left v tp.le
  rw [← mul_assoc,mul_comm t M,mul_assoc, mul_div_cancel₀ _ tp.ne'] at u
  nlinarith only [u,small]

theorem divergence_of_laplace (lb : LaplaceBound p O C T)
    (hc : 0 < C) (k : IsCompact K) (op : IsOpen O) (inc : K ⊆ O) :
    ∃ A : ℝ, 0 < A ∧ DivergenceBound p K A (max 1 T) := by
  obtain ⟨B,e,hb,he,sm,bnd,sc⟩ := scales p k op inc
  refine ⟨cost B C e,by unfold cost price; positivity,?_⟩
  intro f F hf hF eq t ht
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ht
  have tp : 0 < t := by linarith
  let h := e/t
  have hp : 0 < h := div_pos he tp
  obtain ⟨sb,st⟩ := sc t h₁
  have smal := boxSmall hf hp.le
  have w := lb (box h f) (smal.cs k.cthickening) (smal.weaken sb) t h₂
  apply absorb (y:=mass t p (box h f)) (pos ..) (sumPos ..) hb hc h₁ he (div_mul_cancel₀ e tp.ne') sm
  · apply w.trans
    apply mul_le_mul_of_nonneg_left _ hc.le
    exact (le_div_iff₀ (show 0 < h^2 by positivity)).mpr (by
      rw [mul_comm]; exact box_lap eq k hF hp.le st)
  · exact box_undo k hf hp.le st
  · exact grad_energy (hf.cs k) (fun i => (hF i).cs k) eq (fun x hx => bnd x (hf hx)) t
end QSR.DC
