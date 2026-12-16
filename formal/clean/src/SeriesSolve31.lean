import SeriesJet31

/-! The cyclic cubic rows need only the Y-tail of the binormal component. -/
noncomputable section
namespace QSR.Integration.Ord.JetWeight
open QSR.Projection QSR.Projection.Gauged Lead

variable (c : Coeff) (r : Remaining) (z : Pair)

theorem rat_cp_t (i : Fin 4) : Rat 2 ((cp c r z).t i) :=
  ((rat_raw c r z).1 i).neg.div_const _

theorem rat_spin {p : ℕ → Jet → ℝ} (h : ∀ i, Rat 2 (p i)) (i : ℕ) :
    Rat 2 (spin (cf c r z) 3 p i) := by
  unfold spin
  split_ifs
  · exact ((Rat.const _).mul (h (i+1))).sub (Rat.fixed 0)
  · exact ((Rat.const _).mul (h (i+1))).sub ((Rat.const _).mul (h (i-1)))

theorem rat_cp_u (i : Fin 4) : Rat 3 ((cp c r z).u i) := by
  have t := rat_cp_t c r z
  have l := (rat_raw c r z).2.1 i
  have dt := (t i).formal (z:=z)
  have s := rat_spin c r z (rat_atY t) i.val
  exact ((l.up (show 2 ≤ 3 by decide)).add (((Rat.const 2).mul dt).add
    (s.up (by decide)))).div_c_mul 2 Rat.k (fun _ hk => hk)

theorem rat_cp_v (i : Fin 3) : Rat 3 ((cp c r z).v i) := by
  have v := (rat_raw c r z).2.2.1 i
  have u := rat_cp_u c r z
  exact (((v.up (show 2 ≤ 3 by decide)).add (Rat.k.mul (((Rat.const _).mul (u i.castSucc)).sub
    ((Rat.j.mul (Rat.const _)).mul (u i.succ))))).neg.mul Rat.k).div_const _

theorem rat_left (i : Fin 4) : Rat 2 (left (cf c r z) (raw c r z) (cp c r z) i) := by
  have s := rat_spin c r z (rat_atY (rat_cp_t c r z)) i.val
  exact (((rat_raw c r z).2.1 i).add s).div_const 2

theorem rat_algebraic : Rat 2 (algebraic (cf c r z) (raw c r z)) := by
  have l := rat_left c r z
  have v := (rat_raw c r z).2.2.1
  exact ((((Rat.k.pow 2).neg.div_const 2).mul (v 1)).add
    (((Rat.k.pow 2).mul Rat.j).mul (v 2))).add (rat_cov (l 1) (l 2) (l 3))

theorem rat_endRow : Rat 3 (endRow (cf c r z) (raw c r z) (cp c r z)) := by
  have t (i) := (rat_cp_t c r z i).up (show 2 ≤ 3 by decide)
  have u := rat_cp_u c r z
  have v := rat_cp_v c r z
  have tv := rat_tau c
  have R := (rat_raw c r z).2.2.2 2
  obtain ⟨bx,byy⟩ := rat_cf c r z
  have atYdot : Rat 3 (fun s => dot ((cf c r z).BY s)
      ((cp c r z).t 2 s,(cp c r z).u 2 s,(cp c r z).v 1 s)) :=
    byy.inner (b:=3) (w:=fun s => ((cp c r z).t 2 s,(cp c r z).u 2 s,(cp c r z).v 1 s))
      ⟨t 2,u 2,v 1⟩
  have w : Rat 3 (fun s => dot ((cf c r z).BX s)
      ((cp c r z).t 3 s,(cp c r z).u 3 s,(cp c r z).v 2 s)) :=
    bx.inner (b:=3) (w:=fun s => ((cp c r z).t 3 s,(cp c r z).u 3 s,(cp c r z).v 2 s))
      ⟨t 3,u 3,v 2⟩
  let f := cf c r z
  have l := (tv.mul (u 2)).add ((Rat.const (3*f.b)).mul (v 2))
  have r1 := (Rat.k.mul (l.sub ((Rat.const (2*f.a)).mul (v 0)))).sub atYdot
  have r2 := (((Rat.k.mul (t 3)).sub (tv.mul (v 2))).sub
    ((Rat.const f.a).mul (u 2))).div Rat.k (fun _ hk => hk)
  have r3 := (Rat.k.mul Rat.j).mul ((tv.mul (u 3)).sub ((Rat.const f.a).mul (v 1)))
  exact (R.add r1).add ((Rat.const 3).mul ((w.sub r2).sub r3))

end QSR.Integration.Ord.JetWeight
