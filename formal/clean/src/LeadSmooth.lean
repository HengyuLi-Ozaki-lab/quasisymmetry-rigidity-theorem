import LeadRate

noncomputable section
namespace QSR.Integration.Ord.Lead
open QSR.Target QSR.LocalJet
open scoped ContDiff

variable {c : Coeff} {y : Low}
theorem sm_k : ContDiffAt ℝ ∞ k y := by
  unfold k
  fun_prop (disch := norm_num)

theorem sm_j : ContDiffAt ℝ ∞ j y := by
  unfold j
  fun_prop (disch := norm_num)

theorem sm_d : ContDiffAt ℝ ∞ d y := by
  unfold d
  fun_prop (disch := norm_num)

theorem sm_e : ContDiffAt ℝ ∞ e y := by
  unfold e
  fun_prop (disch := norm_num)

theorem sm_i : ContDiffAt ℝ ∞ i y := by
  unfold i
  fun_prop (disch := norm_num)

theorem sm_f : ContDiffAt ℝ ∞ f y := by
  unfold f
  fun_prop (disch := norm_num)

theorem sm_zero : ContDiffAt ℝ ∞ zero y := by
  unfold zero
  fun_prop (disch := norm_num)

theorem sm_shift : ContDiffAt ℝ ∞ shift y := by
  unfold shift
  fun_prop (disch := norm_num)

theorem sm_g (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (g c) y := by
  have hk1 := sm_k (y:=y)
  have hj1 := sm_j (y:=y)
  have he1 := sm_e (y:=y)
  unfold g
  fun_prop (disch := simp [hk])

theorem sm_tau (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (tau c) y := by
  have hk1 := sm_k (y:=y)
  have hg1 := sm_g (c:=c) hk
  unfold tau
  fun_prop (disch := simp [hk])

theorem sm_U₀ (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (U₀ c) y := by
  have hk1 := sm_k (y:=y)
  have hj1 := sm_j (y:=y)
  have hd1 := sm_d (y:=y)
  have htau1 := sm_tau (c:=c) hk
  unfold U₀
  fun_prop (disch := simp [hk])

theorem sm_V₀ (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (V₀ c) y := by
  have hk1 := sm_k (y:=y)
  have hj1 := sm_j (y:=y)
  have hd1 := sm_d (y:=y)
  have he1 := sm_e (y:=y)
  have htau1 := sm_tau (c:=c) hk
  unfold V₀
  fun_prop (disch := simp [hk])

theorem sm_W₀ (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (W₀ c) y := by
  have hk1 := sm_k (y:=y)
  have htau1 := sm_tau (c:=c) hk
  unfold W₀
  fun_prop (disch := simp [hk])

theorem sm_V₁ (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (V₁ c) y := by
  have hk1 := sm_k (y:=y)
  have hV₀1 := sm_V₀ (c:=c) hk
  unfold V₁
  fun_prop (disch := simp [hk])

theorem sm_W₁ (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (W₁ c) y := by
  have hk1 := sm_k (y:=y)
  have hW₀1 := sm_W₀ (c:=c) hk
  unfold W₁
  fun_prop (disch := simp [hk])

theorem sm_Z₁ : ContDiffAt ℝ ∞ (Z₁ c) y := by
  have hk1 := sm_k (y:=y)
  have hj1 := sm_j (y:=y)
  have hd1 := sm_d (y:=y)
  unfold Z₁
  fun_prop (disch := norm_num)

theorem sm_t₀ (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (t₀ c) y := by
  have hk1 := sm_k (y:=y)
  have hj1 := sm_j (y:=y)
  have hd1 := sm_d (y:=y)
  have he1 := sm_e (y:=y)
  unfold t₀
  fun_prop (disch := simp [hk])

theorem sm_t₁ (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (t₁ c) y := by
  have hk1 := sm_k (y:=y)
  have hj1 := sm_j (y:=y)
  have hd1 := sm_d (y:=y)
  have he1 := sm_e (y:=y)
  unfold t₁
  fun_prop (disch := simp [hk])

theorem sm_t₂ : ContDiffAt ℝ ∞ (t₂ c) y := by
  have hk1 := sm_k (y:=y)
  have hj1 := sm_j (y:=y)
  have hd1 := sm_d (y:=y)
  unfold t₂
  fun_prop (disch := norm_num)

theorem sm_dt₀ (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (dt₀ c) y := by
  have hk1 := sm_k (y:=y)
  have hj1 := sm_j (y:=y)
  have hd1 := sm_d (y:=y)
  have he1 := sm_e (y:=y)
  have hi1 := sm_i (y:=y)
  have hf1 := sm_f (y:=y)
  unfold dt₀
  fun_prop (disch := simp [hk])

theorem sm_dt₁ (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (dt₁ c) y := by
  have hk1 := sm_k (y:=y)
  have hj1 := sm_j (y:=y)
  have hd1 := sm_d (y:=y)
  have he1 := sm_e (y:=y)
  have hi1 := sm_i (y:=y)
  have hf1 := sm_f (y:=y)
  unfold dt₁
  fun_prop (disch := simp [hk])

theorem sm_dt₂ : ContDiffAt ℝ ∞ (dt₂ c) y := by
  have hk1 := sm_k (y:=y)
  have hj1 := sm_j (y:=y)
  have hd1 := sm_d (y:=y)
  have he1 := sm_e (y:=y)
  have hi1 := sm_i (y:=y)
  unfold dt₂
  fun_prop (disch := norm_num)

theorem sm_u₀ (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (u₀ c) y := by
  have hk1 := sm_k (y:=y)
  have hU₀1 := sm_U₀ (c:=c) hk
  have hV₀1 := sm_V₀ (c:=c) hk
  have hV₁1 := sm_V₁ (c:=c) hk
  have ht₁1 := sm_t₁ (c:=c) hk
  have hdt₀1 := sm_dt₀ (c:=c) hk
  unfold u₀
  fun_prop (disch := simp [hk])

theorem sm_u₁ (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (u₁ c) y := by
  have hk1 := sm_k (y:=y)
  have hd1 := sm_d (y:=y)
  have hU₀1 := sm_U₀ (c:=c) hk
  have hV₀1 := sm_V₀ (c:=c) hk
  have hW₀1 := sm_W₀ (c:=c) hk
  have hV₁1 := sm_V₁ (c:=c) hk
  have hW₁1 := sm_W₁ (c:=c) hk
  have hZ₁1 := sm_Z₁ (c:=c) (y:=y)
  have ht₀1 := sm_t₀ (c:=c) hk
  have ht₂1 := sm_t₂ (c:=c) (y:=y)
  have hdt₁1 := sm_dt₁ (c:=c) hk
  unfold u₁
  fun_prop (disch := simp [hk])

theorem sm_u₂ (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (u₂ c) y := by
  have hk1 := sm_k (y:=y)
  have hd1 := sm_d (y:=y)
  have hW₀1 := sm_W₀ (c:=c) hk
  have hW₁1 := sm_W₁ (c:=c) hk
  have hZ₁1 := sm_Z₁ (c:=c) (y:=y)
  have ht₁1 := sm_t₁ (c:=c) hk
  have hdt₂1 := sm_dt₂ (c:=c) (y:=y)
  unfold u₂
  fun_prop (disch := simp [hk])

theorem sm_v₀ (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (v₀ c) y := by
  have hk1 := sm_k (y:=y)
  have hj1 := sm_j (y:=y)
  have hu₀1 := sm_u₀ (c:=c) hk
  have hu₁1 := sm_u₁ (c:=c) hk
  unfold v₀
  fun_prop (disch := simp [hk])

theorem sm_v₁ (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (v₁ c) y := by
  have hk1 := sm_k (y:=y)
  have hj1 := sm_j (y:=y)
  have hu₁1 := sm_u₁ (c:=c) hk
  have hu₂1 := sm_u₂ (c:=c) hk
  unfold v₁
  fun_prop (disch := simp [hk])

theorem sm_wc (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (wc c) y := by
  have hk1 := sm_k (y:=y)
  have hj1 := sm_j (y:=y)
  have hu₂1 := sm_u₂ (c:=c) hk
  have hv₀1 := sm_v₀ (c:=c) hk
  have hv₁1 := sm_v₁ (c:=c) hk
  unfold wc
  fun_prop (disch := simp [hk])

theorem sm_wb (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (wb c) y := by
  have hk1 := sm_k (y:=y)
  have hj1 := sm_j (y:=y)
  have hd1 := sm_d (y:=y)
  have hg1 := sm_g (c:=c) hk
  unfold wb
  fun_prop (disch := simp [hk])

theorem sm_dg (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (dg c) y := by
  have hk1 := sm_k (y:=y)
  have hj1 := sm_j (y:=y)
  have hd1 := sm_d (y:=y)
  have he1 := sm_e (y:=y)
  have hf1 := sm_f (y:=y)
  unfold dg
  fun_prop (disch := simp [hk])

theorem sm_dw (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (dw c) y := by
  have hk1 := sm_k (y:=y)
  have hj1 := sm_j (y:=y)
  have hd1 := sm_d (y:=y)
  have he1 := sm_e (y:=y)
  have hi1 := sm_i (y:=y)
  have hg1 := sm_g (c:=c) hk
  have hdg1 := sm_dg (c:=c) hk
  unfold dw
  fun_prop (disch := simp [hk])

theorem sm_pre (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (pre c) y := by
  have hk1 := sm_k (y:=y)
  have hj1 := sm_j (y:=y)
  have hu₁1 := sm_u₁ (c:=c) hk
  have hv₀1 := sm_v₀ (c:=c) hk
  unfold pre
  fun_prop (disch := simp [hk])

theorem sm_M (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (M c) y := by
  have hk1 := sm_k (y:=y)
  have hj1 := sm_j (y:=y)
  have hd1 := sm_d (y:=y)
  have he1 := sm_e (y:=y)
  have htau1 := sm_tau (c:=c) hk
  have hU₀1 := sm_U₀ (c:=c) hk
  have hV₁1 := sm_V₁ (c:=c) hk
  have hW₁1 := sm_W₁ (c:=c) hk
  have hZ₁1 := sm_Z₁ (c:=c) (y:=y)
  have ht₂1 := sm_t₂ (c:=c) (y:=y)
  have hu₁1 := sm_u₁ (c:=c) hk
  have hu₂1 := sm_u₂ (c:=c) hk
  have hv₀1 := sm_v₀ (c:=c) hk
  have hv₁1 := sm_v₁ (c:=c) hk
  have hdw1 := sm_dw (c:=c) hk
  unfold M
  fun_prop (disch := simp [hk])

theorem sm_rho (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (rho c) y := by
  have hpre1 := sm_pre (c:=c) hk
  have hM1 := sm_M (c:=c) hk
  unfold rho
  fun_prop (disch := simp [hk])

theorem sm_slope (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (slope c) y := by
  exact (sm_rho (c:=c) (y:=zero y) hk).comp y sm_zero

theorem sm_reduced (ha : c.a ≠ 0) (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (reduced c) y := by
  have hslope1 := sm_slope (c:=c) hk
  unfold reduced
  fun_prop (disch := simp [ha, hk])

theorem sm_total (ha : c.a ≠ 0) (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (total c) y := by
  have hrho1 := sm_rho (c:=c) hk
  unfold total
  fun_prop (disch := simp [ha, hk])

theorem sm_x₀ (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (x₀ c) y := by
  have hk1 := sm_k (y:=y)
  have hj1 := sm_j (y:=y)
  have hd1 := sm_d (y:=y)
  have he1 := sm_e (y:=y)
  have htau1 := sm_tau (c:=c) hk
  have hU₀1 := sm_U₀ (c:=c) hk
  have hV₁1 := sm_V₁ (c:=c) hk
  have hW₁1 := sm_W₁ (c:=c) hk
  have ht₁1 := sm_t₁ (c:=c) hk
  have hu₀1 := sm_u₀ (c:=c) hk
  have hu₁1 := sm_u₁ (c:=c) hk
  have hu₂1 := sm_u₂ (c:=c) hk
  have hv₀1 := sm_v₀ (c:=c) hk
  have hv₁1 := sm_v₁ (c:=c) hk
  unfold x₀
  fun_prop (disch := simp [hk])

theorem sm_xr (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (xr c) y := by
  have hk1 := sm_k (y:=y)
  have hj1 := sm_j (y:=y)
  have hd1 := sm_d (y:=y)
  have htau1 := sm_tau (c:=c) hk
  have hV₀1 := sm_V₀ (c:=c) hk
  unfold xr
  fun_prop (disch := simp [hk])

theorem sm_remainder (ha : c.a ≠ 0) (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (remainder c) y := by
  have hk1 := sm_k (y:=y)
  have hj1 := sm_j (y:=y)
  have hd1 := sm_d (y:=y)
  have hM1 := sm_M (c:=c) hk
  have hx₀1 := sm_x₀ (c:=c) hk
  have hxr1 := sm_xr (c:=c) hk
  unfold remainder
  fun_prop (disch := simp [ha, hk])

theorem sm_P (ha : c.a ≠ 0) (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (P c) y := by
  have hk1 := sm_k (y:=y)
  have hj1 := sm_j (y:=y)
  have hd1 := sm_d (y:=y)
  unfold P
  fun_prop (disch := simp [ha, hk])

theorem sm_Q (ha : c.a ≠ 0) (hk : k y ≠ 0) : ContDiffAt ℝ ∞ (Q c) y := by
  have hk1 := sm_k (y:=y)
  have hg1 := sm_g (c:=c) hk
  unfold Q
  fun_prop (disch := simp [ha, hk])

def lowR (c : Coeff) (y : Low) :=
  remainder c y + fderiv ℝ (total c) y (shift y)

theorem lowR_smooth (ha : c.a ≠ 0) (hk : k y ≠ 0) :
    ContDiffAt ℝ 2 (lowR c) y := by
  have t := ((sm_total ha hk).fderiv_right (m:=2) (by decide)).clm_apply
    (sm_shift.of_le (m:=2) (by decide))
  exact ((sm_remainder ha hk).of_le (m:=2) (by decide)).add t
end QSR.Integration.Ord.Lead
