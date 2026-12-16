import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

noncomputable section
namespace QSR.FiniteTurn
open Set Filter
open scoped ContDiff Topology

/-- On every nontrivial branch emerging from a zero, the logarithmic
slope has no finite bound. No order of vanishing is assumed at the endpoint. -/
theorem endpoint_amplification {a b : ℝ} (ab : a < b) {p : ℝ → ℝ}
    (sm : ContDiff ℝ 1 p) (z : p a = 0) (nz : p b ≠ 0) (M : ℝ) :
    ∃ t ∈ Ioo a b, M * |p t| < |deriv p t| := by
  by_contra! bounded
  have dc : Continuous (deriv p) := sm.continuous_deriv (by norm_num)
  have closed : IsClosed {t | |deriv p t| ≤ M * |p t|} :=
    isClosed_le dc.abs (continuous_const.mul sm.continuous.abs)
  have ext : Icc a b ⊆ {t | |deriv p t| ≤ M * |p t|} := by
    rw [←closure_Ioo ab.ne]
    exact closed.closure_subset_iff.mpr (fun t ht => bounded t ht)
  have bound := norm_le_gronwallBound_of_norm_deriv_right_le (δ:=0) (ε:=0) (K:=M)
    (a:=a) (b:=b) sm.continuous.continuousOn
    (fun t _ => (sm.differentiable le_rfl t).hasDerivAt.hasDerivWithinAt)
    (by rw [z,norm_zero]) (fun t ht => by
      simpa [Real.norm_eq_abs] using ext (Ico_subset_Icc_self ht))
    b (right_mem_Icc.mpr ab.le)
  rw [gronwallBound_ε0_δ0] at bound
  exact nz (norm_le_zero_iff.mp bound)

/-- The Cramer multiplier in the finite-order flux elimination becomes as
small as required on the surviving meridional branch. -/
theorem small_cramer_multiplier {a b : ℝ} (ab : a < b) {p v F T q : ℝ → ℝ}
    (sm : ContDiff ℝ 1 p) (z : p a = 0) (nz : p b ≠ 0)
    (product : ∀ t∈Ioo a b, p t = v t * F t)
    {v₀ T₀ M ε : ℝ} (vpos : 0 < v₀) (Tpos : 0 < T₀) (ep : 0 < ε) (mp : 0 ≤ M)
    (bounds : ∀ t∈Ioo a b, v₀ ≤ |v t| ∧ T₀ ≤ |T t| ∧ |q t| ≤ M) :
    ∃ t∈Ioo a b, let D := T t * deriv p t - F t * q t
      D ≠ 0 ∧ |F t / D| < ε := by
  let L := (M+1/ε)/(T₀*v₀)
  have lp : 0 < L := div_pos (by positivity) (mul_pos Tpos vpos)
  obtain ⟨t,ht,large⟩ := endpoint_amplification ab sm z nz L
  obtain ⟨hv,hT,hq⟩ := bounds t ht
  have pabs : |p t| = |v t| * |F t| := by rw [product _ ht,abs_mul]
  have low : v₀ * |F t| ≤ |p t| := pabs ▸ mul_le_mul_of_nonneg_right hv (abs_nonneg _)
  have big := lt_of_le_of_lt (mul_le_mul_of_nonneg_left low lp.le) large
  have prod : (M+1/ε)*|F t| < |T t * deriv p t| := by
    calc
      _ = T₀*(L*(v₀*|F t|)) := by dsimp [L]; field_simp; ring
      _ < T₀*|deriv p t| := mul_lt_mul_of_pos_left big Tpos
      _ ≤ |T t * deriv p t| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hT (abs_nonneg _)
  have qbound : |F t * q t| ≤ M*|F t| := by
    rw [abs_mul,mul_comm M]; exact mul_le_mul_of_nonneg_left hq (abs_nonneg _)
  let D := T t * deriv p t - F t * q t
  have triangle : |T t * deriv p t| ≤ |D| + |F t * q t| := by
    simpa [D] using abs_add_le (T t * deriv p t - F t * q t) (F t * q t)
  have short : (1/ε)*|F t| < |D| := by linarith only [prod,qbound,triangle]
  have dp : 0 < |D| := lt_of_le_of_lt (mul_nonneg (by positivity) (abs_nonneg _)) short
  refine ⟨t,ht,(abs_pos.mp dp),?_⟩
  rw [abs_div]
  apply (div_lt_iff₀ dp).mpr
  have h : ε*((1/ε)*|F t|) < ε*|D| := mul_lt_mul_of_pos_left short ep
  simpa [←mul_assoc,ep.ne'] using h
/-- The two coefficients recover the physical flux differential. -/
theorem cramer_reconstruction {T F Q P : ℝ} (h : T*P-F*Q ≠ 0) :
    (P/(T*P-F*Q))*T + (-F/(T*P-F*Q))*Q = 1 ∧
    (P/(T*P-F*Q))*F + (-F/(T*P-F*Q))*P = 0 := by
  constructor <;> field_simp <;> ring

open scoped RealInnerProductSpace

/-- A quantitative ellipticity bound for the scalar factor with the
small multiplier. The bound is valid for every covector. -/
theorem elliptic_factor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v e : E) {d : ℝ} (hd : 2 * |d| * ‖e‖*‖v‖ < 1) :
    ∃ c : ℝ, 0<c ∧ ∀ x : E, c*‖x‖^2 ≤ ‖x‖^2 + 2*d*⟪e,x⟫*⟪v,x⟫ := by
  refine ⟨1-2 * |d| * ‖e‖*‖v‖, sub_pos.mpr hd, ?_⟩
  intro x
  have b := mul_le_mul (abs_real_inner_le_norm e x) (abs_real_inner_le_norm v x)
    (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have pos : 0 ≤ 2*|d| := by positivity
  have h := mul_le_mul_of_nonneg_left b pos
  have bound := neg_abs_le (2*d*⟪e,x⟫*⟪v,x⟫)
  norm_num only [abs_mul, show |(2:ℝ)| = 2 by norm_num] at bound
  linarith only [h,bound]

/-- A nonperiodic local branch crosses the simple turn p(t)=t; the
estimate holds for every positive tolerance on the same fixed interval. -/
theorem simple_turn_witness {ε : ℝ} (ep : 0<ε) :
    ∃ t∈Ioo (0:ℝ) 1, (1:ℝ) ≠ 0 ∧ |t/1|<ε := by
  have h := small_cramer_multiplier (a:=0) (b:=1) zero_lt_one (p:=id)
    (v:=fun _ => 1) (F:=id) (T:=fun _ => 1) (q:=fun _ => 0)
    contDiff_id rfl one_ne_zero (fun _ _ => by simp)
    (v₀:=1) (T₀:=1) (M:=0) zero_lt_one zero_lt_one ep le_rfl
    (fun _ _ => by norm_num)
  simpa using h

#print axioms endpoint_amplification
#print axioms small_cramer_multiplier
#print axioms cramer_reconstruction
#print axioms elliptic_factor
#print axioms simple_turn_witness
end QSR.FiniteTurn
