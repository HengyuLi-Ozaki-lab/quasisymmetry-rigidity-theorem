import RegBase

/-! Regularity on the open set of jets where k is nonzero. -/
noncomputable section
namespace QSR.Integration.Ord.Lead
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
open scoped ContDiff

variable {c : Coeff} {r : Remaining} {z : Pair} {x : Jet}

theorem sm_left (ha : c.a ≠ 0) (hk : k x.1 ≠ 0) (i : Fin 4) :
    ContDiffAt ℝ ∞ (left (cf c r z) (raw c r z) (cp c r z) i) x := by
  have t := sm_cp_t (r:=r) (z:=z) ha hk
  have s := sm_spin (c:=c) (r:=r) (z:=z) (reg_atY t) i.val
  have l := (sm_raw (r:=r) (z:=z) ha hk).2.1 i
  exact (l.add s).div_const 2

theorem sm_algebraic (ha : c.a ≠ 0) (hk : k x.1 ≠ 0) :
    ContDiffAt ℝ ∞ (algebraic (cf c r z) (raw c r z)) x := by
  have kv : ContDiffAt ℝ ∞ (cf c r z).k x := sm_k.comp x contDiffAt_fst
  have jv : ContDiffAt ℝ ∞ (cf c r z).S x := sm_j.comp x contDiffAt_fst
  have a := sm_left (r:=r) (z:=z) ha hk 1
  have b := sm_left (r:=r) (z:=z) ha hk 2
  have d := sm_left (r:=r) (z:=z) ha hk 3
  have v1 := (sm_raw (r:=r) (z:=z) ha hk).2.2.1 1
  have v2 := (sm_raw (r:=r) (z:=z) ha hk).2.2.1 2
  have ne : (cf c r z).k x ≠ 0 := hk
  unfold algebraic
  have co := ((kv.pow 2).neg.mul a).add
    (((contDiffAt_const (c:=(2:ℝ))).mul (kv.pow 2) |>.mul jv).mul b)
  have den := (contDiffAt_const (c:=(3:ℝ))).div (kv.pow 2) (pow_ne_zero _ ne)
  have last := den.add (((contDiffAt_const (c:=(3:ℝ))).mul (kv.pow 2)).mul (jv.pow 2))
  exact ((((kv.pow 2).neg.div_const 2).mul v1).add (((kv.pow 2).mul jv).mul v2)).add
    (co.sub (last.mul d))

theorem sm_cg (ha : c.a ≠ 0) (hk : k x.1 ≠ 0) :
    ContDiffAt ℝ ∞ (cg c r z) x := by
  have kv := (sm_k (y:=x.1)).comp x contDiffAt_fst
  have jv := (sm_j (y:=x.1)).comp x contDiffAt_fst
  have dv := (sm_d (y:=x.1)).comp x contDiffAt_fst
  have ev := (sm_e (y:=x.1)).comp x contDiffAt_fst
  have t1 := sm_cp_t (r:=r) (z:=z) ha hk 1
  have t2 := sm_cp_t (r:=r) (z:=z) ha hk 2
  have t3 := sm_cp_t (r:=r) (z:=z) ha hk 3
  unfold cg
  refine (sm_algebraic ha hk).sub ?_
  unfold dwCoeff
  fun_prop (disch := simp [hk])

theorem sm_endRow (ha : c.a ≠ 0) (hk : k x.1 ≠ 0) :
    ContDiffAt ℝ ∞ (endRow (cf c r z) (raw c r z) (cp c r z)) x := by
  have kv : ContDiffAt ℝ ∞ (cf c r z).k x := sm_k.comp x contDiffAt_fst
  have jv : ContDiffAt ℝ ∞ (cf c r z).S x := sm_j.comp x contDiffAt_fst
  have tv : ContDiffAt ℝ ∞ (cf c r z).τ x := (sm_tau (c:=c) hk).comp x contDiffAt_fst
  have R := (sm_raw (r:=r) (z:=z) ha hk).2.2.2 2
  have t2 := sm_cp_t (r:=r) (z:=z) ha hk 2
  have t3 := sm_cp_t (r:=r) (z:=z) ha hk 3
  have u2 := sm_cp_u (r:=r) (z:=z) ha hk 2
  have u3 := sm_cp_u (r:=r) (z:=z) ha hk 3
  have v0 := sm_cp_v (r:=r) (z:=z) ha hk 0
  have v1 := sm_cp_v (r:=r) (z:=z) ha hk 1
  have v2 := sm_cp_v (r:=r) (z:=z) ha hk 2
  obtain ⟨bx,byy⟩ := sm_cf (c:=c) (r:=r) (z:=z) hk
  have y : ContDiffAt ℝ ∞ (fun s => dot ((cf c r z).BY s)
      ((cp c r z).t 2 s,(cp c r z).u 2 s,(cp c r z).v 1 s)) x :=
    sdot.contDiffAt.comp x (byy.prodMk (t2.prodMk (u2.prodMk v1)))
  have w : ContDiffAt ℝ ∞ (fun s => dot ((cf c r z).BX s)
      ((cp c r z).t 3 s,(cp c r z).u 3 s,(cp c r z).v 2 s)) x :=
    sdot.contDiffAt.comp x (bx.prodMk (t3.prodMk (u3.prodMk v2)))
  have ne : (cf c r z).k x ≠ 0 := hk
  let f := cf c r z
  have l := (tv.mul u2).add ((contDiffAt_const (c:=3*f.b)).mul v2)
  have r1 := (kv.mul (l.sub ((contDiffAt_const (c:=2*f.a)).mul v0))).sub y
  have r2 := (((kv.mul t3).sub (tv.mul v2)).sub
    ((contDiffAt_const (c:=f.a)).mul u2)).div kv ne
  have r3 := (kv.mul jv).mul ((tv.mul u3).sub ((contDiffAt_const (c:=f.a)).mul v1))
  exact (R.add r1).add ((contDiffAt_const (c:=(3:ℝ))).mul ((w.sub r2).sub r3))

theorem sm_cy (ha : c.a ≠ 0) (hk : k x.1 ≠ 0) :
    ContDiffAt ℝ ∞ (cy c r z) x := by
  have kv := (sm_k (y:=x.1)).comp x contDiffAt_fst
  have jv := (sm_j (y:=x.1)).comp x contDiffAt_fst
  have dv := (sm_d (y:=x.1)).comp x contDiffAt_fst
  have ev := (sm_e (y:=x.1)).comp x contDiffAt_fst
  have v1 := sm_cp_v (r:=r) (z:=z) ha hk 1
  have u3 := sm_cp_u (r:=r) (z:=z) ha hk 3
  have v2 := sm_cp_v (r:=r) (z:=z) ha hk 2
  unfold cy
  refine (sm_endRow ha hk).sub ?_
  unfold dwPos
  fun_prop (disch := simp [hk])

end QSR.Integration.Ord.Lead
