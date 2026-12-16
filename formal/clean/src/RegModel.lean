import Universal

/-! Regularity of the actual remainder on jet space. The first row uses
the K and p stored in r, with no compatibility condition on c.K or c.p. -/
noncomputable section
namespace QSR.Integration.Ord.Lead
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
open scoped ContDiff

variable {c : Coeff} {r : Remaining} {z : Pair} {x : Jet}

theorem sm_measuredR {y : Low} (hk : k y ≠ 0) :
    ContDiffAt ℝ ∞ (measuredR c) y := by
  unfold measuredR
  split
  · exact contDiffAt_const
  · rename_i ha
    exact (sm_remainder ha hk).add
      (((sm_total ha hk).fderiv_right (m:=∞) (by simp)).clm_apply sm_shift)

theorem sm_first (ha : c.a ≠ 0) (hk : 0 < k x.1) :
    ContDiffAt ℝ ∞ (firstModel c r).rowR x ∧ ContDiffAt ℝ ∞ (firstModel c r).dr x := by
  let A := firstModel c r
  have hp : ContDiffAt ℝ ∞ A.p x.1 := sm_P (c:=c) ha hk.ne'
  have hq : ContDiffAt ℝ ∞ A.q x.1 := sm_Q (c:=c) ha hk.ne'
  have hr : ContDiffAt ℝ ∞ A.lowR x.1 :=
    sm_measuredR (c:=⟨c.a,c.b,c.l,r.K₀,r.p₂⟩) hk.ne'
  have low : ContDiffAt ℝ ∞ lowRate x := by unfold lowRate; fun_prop
  have dx {g : Low → ℝ} (h : ContDiffAt ℝ ∞ g x.1) :
      ContDiffAt ℝ ∞ (fun z : Jet => fderiv ℝ g z.1 (lowRate z)) x :=
    ((h.fderiv_right (m:=∞) (by simp)).comp x contDiffAt_fst).clm_apply low
  exact ⟨(((hp.comp x contDiffAt_fst).mul contDiffAt_snd.fst).add
      ((hq.comp x contDiffAt_fst).mul contDiffAt_snd.snd)).add (hr.comp x contDiffAt_fst),
    (((dx hp).mul contDiffAt_snd.fst).add ((dx hq).mul contDiffAt_snd.snd)).add (dx hr)⟩

theorem sm_Wfun_inf (ha : c.a ≠ 0) (hk : 0 < k x.1) :
    ContDiffAt ℝ ∞ (Wfun c r) x := by
  have low : ContDiffAt ℝ ∞ lowRate x := by unfold lowRate; fun_prop
  have b := (((sm_baseG (c:=c) hk.ne').fderiv_right (m:=∞) (by simp)).comp x
    contDiffAt_fst).clm_apply low
  have kd := ((sm_k (y:=x.1)).mul sm_d).comp x contDiffAt_fst
  have r0 := (sm_first (r:=r) ha hk).1
  exact (b.add ((kd.mul r0).div_const 3)).add (sm_cg ha hk.ne')

theorem sm_Wfun (ha : c.a ≠ 0) (hk : 0 < k x.1) : ContDiffAt ℝ 2 (Wfun c r) x :=
  (sm_Wfun_inf ha hk).of_le (by decide)

theorem sm_lowerH_inf (ha : c.a ≠ 0) (hk : 0 < k x.1) :
    ContDiffAt ℝ ∞ (lowerH c r) x := by
  have dw := sm_formalD (z:=0) (sm_Wfun_inf (r:=r) ha hk)
  have kd := ((sm_k (y:=x.1)).mul sm_d).comp x contDiffAt_fst
  have r0 : ContDiffAt ℝ ∞ (fun t => rOne (firstModel c r) t 0) x := by
    simp only [rOne,Prod.fst_zero,Prod.snd_zero,mul_zero,zero_add]
    exact (sm_first ha hk).2
  exact (dw.add ((kd.mul r0).div_const 3)).add (sm_cy ha hk.ne')

theorem sm_lowerH (ha : c.a ≠ 0) (hk : 0 < k x.1) : ContDiffAt ℝ 1 (lowerH c r) x :=
  (sm_lowerH_inf ha hk).of_le (by decide)

end QSR.Integration.Ord.Lead
