import RegSeries

/-! The full lower layer at order three, the two magnetic frame vectors,
and the solved coefficients entering the residual rows. -/
noncomputable section
namespace QSR.Integration.Ord.Lead
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
open scoped ContDiff

variable {c : Coeff} {r : Remaining} {z : Pair} {x : Jet}

theorem sm_raw (ha : c.a ≠ 0) (hk : k x.1 ≠ 0) :
    (∀ i, ContDiffAt ℝ ∞ ((raw c r z).rad i) x) ∧
    (∀ i, ContDiffAt ℝ ∞ ((raw c r z).lng i) x) ∧
    (∀ i, ContDiffAt ℝ ∞ ((raw c r z).vol i) x) ∧
    (∀ i, ContDiffAt ℝ ∞ ((raw c r z).rot i) x) := by
  let p := config c r z
  have g : RegSeries x (pos p (quadratic c) (emptyPos 3)) := sm_pos ha hk
  obtain ⟨a,b,d⟩ := reg_shift (reg_rest 3 g)
  have e := reg_num (c:=c) (r:=r) (z:=z) hk 3 g
  have v := reg_rest 3 (reg_arc (c:=c) (r:=r) (z:=z) hk g)
  have h1 := reg_conv dot sdot e d
  have h2 := reg_conv dot sdot e v
  have h3 := reg_conv dot sdot v (reg_conv cross scross a b)
  have den : RegSeries x (fun _ => invM4 p) := fun _ _ => contDiffAt_const
  obtain ⟨l,m,_⟩ := reg_shift (reg_rest (3+1) (reg_conv scale sscale den e))
  have h4 := reg_conv dot sdot l b
  have h5 := reg_conv dot sdot m a
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · exact (h1 3 i.val).sub contDiffAt_const
  · exact (h2 3 i.val).sub contDiffAt_const
  · exact (h3 (3-1) i.val).sub contDiffAt_const
  · exact ((h4 (3-1) i.val).sub (h5 (3-1) i.val)).sub contDiffAt_const

theorem sm_cf (hk : k x.1 ≠ 0) :
    ContDiffAt ℝ ∞ (cf c r z).BX x ∧ ContDiffAt ℝ ∞ (cf c r z).BY x := by
  let p := config c r z
  have den : RegSeries x (fun _ => invM p) := fun _ _ => contDiffAt_const
  have zero : RegSeries x (pos p (emptyPos 2) (emptyPos 3)) := reg_pos hk (reg_empty 2)
  have e := reg_num (c:=c) (r:=r) (z:=z) hk 2 zero
  have a := reg_rest 2 (reg_conv scale sscale den e)
  exact ⟨a 1 0, a 1 1⟩

theorem sm_cp_t (ha : c.a ≠ 0) (hk : k x.1 ≠ 0) (i : Fin 4) :
    ContDiffAt ℝ ∞ ((cp c r z).t i) x :=
  ((sm_raw (r:=r) (z:=z) ha hk).1 i).neg.div_const _

theorem sm_spin {p : ℕ → Jet → ℝ} (sm : ∀ i, ContDiffAt ℝ ∞ (p i) x) (i : ℕ) :
    ContDiffAt ℝ ∞ (spin (cf c r z) 3 p i) x := by
  unfold spin
  split_ifs
  · exact (contDiffAt_const.mul (sm (i+1))).sub contDiffAt_const
  · exact (contDiffAt_const.mul (sm (i+1))).sub (contDiffAt_const.mul (sm (i-1)))

theorem sm_cp_u (ha : c.a ≠ 0) (hk : k x.1 ≠ 0) (i : Fin 4) :
    ContDiffAt ℝ ∞ ((cp c r z).u i) x := by
  have kv : ContDiffAt ℝ ∞ (cf c r z).k x := sm_k.comp x contDiffAt_fst
  have t := sm_cp_t (r:=r) (z:=z) ha hk
  have l := (sm_raw (r:=r) (z:=z) ha hk).2.1 i
  have d := sm_formalD (z:=z) (t i)
  have s := sm_spin (c:=c) (r:=r) (z:=z) (reg_atY t) i.val
  exact (l.add ((contDiffAt_const.mul d).add s)).div
    ((contDiffAt_const (c:=(2:ℝ))).mul kv) (mul_ne_zero (by norm_num) hk)

theorem sm_cp_v (ha : c.a ≠ 0) (hk : k x.1 ≠ 0) (i : Fin 3) :
    ContDiffAt ℝ ∞ ((cp c r z).v i) x := by
  have kv : ContDiffAt ℝ ∞ (cf c r z).k x := sm_k.comp x contDiffAt_fst
  have sv : ContDiffAt ℝ ∞ (cf c r z).S x := sm_j.comp x contDiffAt_fst
  have v := (sm_raw (r:=r) (z:=z) ha hk).2.2.1 i
  have u := sm_cp_u (r:=r) (z:=z) ha hk
  exact ((v.add (kv.mul ((contDiffAt_const.mul (u i.castSucc)).sub
    ((sv.mul contDiffAt_const).mul (u i.succ))))).neg.mul kv).div_const _

end QSR.Integration.Ord.Lead
