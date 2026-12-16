import QSR.TokamakCutoffAssembly
import QSR.TokamakLogProfile

/-! A sufficient scalar-only criterion with the explicit physical phase.
It includes the order of constants, both cutoff radii, the five layer weights,
and a cofinal integer sequence. -/
noncomputable section
namespace QSR.TokamakRellich
open QSR.LocalJet QSR.Target QSR.TokamakScalarCommutator Set Metric Filter
open scoped Topology ContDiff

/-- The family H_n(t) = L t + a L exp(-t), L = n+1/4, meets all geometric
and cutoff requirements automatically on a small fixed ball. Only the
actual scalar inequality, uniform in n and with its constant C, is input. -/
theorem patch_of_model_estimate {O : Set V} {x : V} {P : Coefficients}
    {K C a R₀ : ℝ} {N₀ : ℕ} (opened : IsOpen O) (mark : x ∈ O) (Kpos : 0 ≤ K)
    (cp : 0 < C) (ap : 0 < a) (rpos : 0 < R₀) (curvature : 4*C*(120*K) ≤ a)
    (scalar : ∀ n : ℕ, N₀ ≤ n → let s := (n:ℝ)+1/4
      TokamakScalarCarleman P x R₀ n C (logProfile s (a*s))) :
    TokamakScalarEstimateOnPatch P K x O := by
  let E := 4*C*(120*K)
  have en : 0 ≤ E := by dsimp [E]; positivity
  obtain ⟨d,dp,inside⟩ := Metric.mem_nhds_iff.mp (opened.mem_nhds mark)
  let R := min R₀ (min 1 (min (1/(1+E)) (1/(2*a))))
  have rp : 0 < R := lt_min rpos (lt_min zero_lt_one (lt_min (by positivity) (by positivity)))
  have old : R ≤ R₀ := min_le_left _ _
  have rest : R ≤ min 1 (min (1/(1+E)) (1/(2*a))) := min_le_right _ _
  obtain ⟨unit,es,small⟩ := le_min_iff.mp rest |>.imp_right le_min_iff.mp
  let r := (min R d)/4
  have hr : 0 < r := div_pos (lt_min rp dp) (by norm_num)
  have hR : 2*r < R := by dsimp only [r]; linarith [min_le_left R d,lt_min rp dp]
  have hd : 2*r < d := by dsimp only [r]; linarith [min_le_right R d,lt_min rp dp]
  have sub : closedBall x (2*r) ⊆ O := (closedBall_subset_ball hd).trans inside
  have gain (j : Fin 3) : E*R^(4-j.val) ≤ 1 := by
    have b : E*R ≤ 1 := by
      have w := (le_div_iff₀ (by positivity : 0 < 1+E)).mp es
      nlinarith only [w,rp.le]
    obtain ⟨l,hl⟩ : ∃ l : ℕ, 4-j.val=l+1 := ⟨3-j.val,by have := j.isLt; omega⟩
    rw [hl,pow_succ]
    exact (mul_le_mul_of_nonneg_left
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ rp.le unit (n:=l)) rp.le) en).trans b
  refine ⟨r/2,r,R,1/2,C,half_pos hr,by linarith,by linarith,hR,sub,by norm_num,cp,gain,?_⟩
  intro Z
  let n := max N₀ (max 1 ⌈Z⌉₊)
  have n0 : N₀ ≤ n := le_max_left _ _
  have n1 : 1 ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have large : Z ≤ (n:ℝ) := (Nat.le_ceil Z).trans (by exact_mod_cast (le_max_right 1 ⌈Z⌉₊).trans (le_max_right N₀ _))
  have npos : 1 ≤ (n:ℝ) := by exact_mod_cast n1
  let s := (n:ℝ)+1/4
  have sp : 0 < s := by dsimp only [s]; linarith
  let H := logProfile s (a*s)
  obtain ⟨sm,_,dd⟩ := log_profile_derivatives s (a*s)
  obtain ⟨_,_,mono,gap⟩ := log_profile_cutoff_conditions x ap sp rp small
  refine ⟨n,large,npos,H,sm.continuous,?_,mono.mono (Ici_subset_Ici.mpr
    (neg_le_neg (Real.log_le_log (by linarith) hR.le))),?_,?_,?_,?_⟩
  · rw [dd]; fun_prop
  · refine ⟨⌈s⌉₊,a*s,0,?_⟩
    intro t ht
    have e := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)) (mul_nonneg ap.le sp.le)
    change s*t+a*s*Real.exp (-t) ≤ _
    linarith only [e,mul_le_mul_of_nonneg_right (Nat.le_ceil s) ht]
  · intro z hz _
    change 0 ≤ deriv (deriv (logProfile s (a*s))) (-Real.log z) ∧ _
    simp only [H,dd,neg_neg,Real.exp_log hz]
    have nn : 0 ≤ (n:ℝ) := by positivity
    have al : (n:ℝ) ≤ s := by dsimp [s]; linarith
    have e := mul_le_mul_of_nonneg_right (mul_le_mul curvature al nn ap.le) hz.le
    exact ⟨by positivity,by linarith only [e]⟩
  · have hl : 0 ≤ Real.log (r/(r/2)) := Real.log_nonneg ((one_le_div (half_pos hr)).mpr (by linarith))
    have b := gap (r/2) r (half_pos hr) (by linarith) (by linarith)
    exact (mul_le_mul_of_nonneg_right (by dsimp [s]; linarith : 1/2*(n:ℝ) ≤ 1/2*s) hl).trans b
  · intro f test
    exact scalar n n0 f ⟨test.1,test.2.1,fun y hy => ⟨(test.2.2 hy).1,((test.2.2 hy).2).trans_le old⟩⟩

#print axioms patch_of_model_estimate
end QSR.TokamakRellich
