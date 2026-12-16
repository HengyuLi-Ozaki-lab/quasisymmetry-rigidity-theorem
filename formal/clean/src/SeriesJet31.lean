import SeriesVec31
import Base31
import DRat31

/-! Rational weights of the third lower array. The linear position
term has a weight-zero derivative by the exact frame rate. -/
noncomputable section
namespace QSR.Integration.Ord.JetWeight
open QSR.Projection QSR.Projection.Gauged Lead
open AxisField.Third.LowerWeight (cap cap_mono cap_sum cap_le pos_le)
set_option maxHeartbeats 1000000
variable (c : Coeff) (r : Remaining) (z : Pair)

theorem rat_linear {p : Position ℝ Jet 2} (i : ℕ) :
    let F := pos (config c r z) p (emptyPos 3)
    Rat 0 (formalD z (fun t => (F t 1 i).1)) ∧
    Rat 0 (formalD z (fun t => (F t 1 i).2.1)) ∧
    Rat 0 (formalD z (fun t => (F t 1 i).2.2)) := by
  have zero : Rat 0 (formalD z 0) :=
    (Rat.const 0).congr (fun t _ => (formal_zero z t).symm)
  have dk : Rat 0 (formalD z (fun t => Lead.k t.1)) :=
    Rat.d.congr (fun t ht => (frame_rate z t ht).2.2.symm)
  have ratio : Rat 0 (formalD z (fun t => 1 / Lead.k t.1)) :=
    (Rat.d.neg.div (Rat.k.pow 2) (fun _ ht => pow_ne_zero _ ht)).congr
      (fun t ht => (frame_rate z t ht).1.symm)
  have pair : Rat 0 (formalD z (fun t => Lead.k t.1 * Lead.j t.1)) :=
    ((Rat.d.mul Rat.j).add (Rat.k.mul Rat.e)).congr
      (fun t ht => (frame_rate z t ht).2.1.symm)
  match i with
  | 0 => exact ⟨zero,ratio,pair⟩
  | 1 => exact ⟨zero,zero,dk⟩
  | _+2 => exact ⟨zero,zero,zero⟩

theorem rat_arc {p : Position ℝ Jet 2}
    (a : RSeries posWt (pos (config c r z) p (emptyPos 3))) :
    RSeries cap (arc (config c r z) (pos (config c r z) p (emptyPos 3))) := by
  intro n i
  by_cases hn : n = 0
  · simp only [arc,hn,if_true]
    exact RVec.const _
  let F := pos (config c r z) p (emptyPos 3)
  have dv : Rat (cap n) (formalD z (fun t => (F t n i).1)) ∧
      Rat (cap n) (formalD z (fun t => (F t n i).2.1)) ∧
      Rat (cap n) (formalD z (fun t => (F t n i).2.2)) := by
    by_cases hn1 : n = 1
    · subst n
      exact rat_linear c r z (p:=p) i
    have le : posWt n + 1 ≤ cap n := by unfold posWt cap; split <;> omega
    exact ⟨(a n i).fst.formal.up le,(a n i).snd.formal.up le,(a n i).thd.formal.up le⟩
  have g := (a n i).up (pos_le n)
  simp only [arc,if_neg hn]
  exact ⟨dv.1.sub (Rat.k.left g.snd),(dv.2.1.add (Rat.k.left g.fst)).sub ((rat_tau c).left g.thd),
    dv.2.2.add ((rat_tau c).left g.snd)⟩

theorem rat_numerator (l : ℕ) {p : Position ℝ Jet 2}
    (a : RSeries posWt (pos (config c r z) p (emptyPos 3))) :
    RSeries cap (numerator (config c r z) l (pos (config c r z) p (emptyPos 3))) := by
  let b := config c r z
  have vel := RSeries.scalar (current b) ((rat_arc c r z a).trunc l) cap_mono
  have spin := ((a.trunc l).up pos_le).angular b
  exact fun n i => (vel n i).add (spin n i)

theorem rat_quadratic : RSeries posWt (pos (config c r z) (quadratic c) (emptyPos 3)) := by
  have t (i : Fin 3) : Rat 1 ((quadratic c).t i) := (rat_pos_t c i).up (by decide)
  have u (i : Fin 3) : Rat 1 ((quadratic c).u i) := rat_pos_u c i
  have v (i : Fin 2) : Rat 1 ((quadratic c).v i) := rat_pos_v c i
  have bin (i : ℕ) : Rat 1 (vCoeff (quadratic c) i) := by
    cases i with
    | zero => exact rat_middle c
    | succ i => exact rat_atY v i
  apply rat_pos
  intro i
  exact ⟨rat_atY t i,rat_atY u i,bin i⟩

theorem rat_raw :
    (∀ i, Rat 2 ((raw c r z).rad i)) ∧ (∀ i, Rat 2 ((raw c r z).lng i)) ∧
    (∀ i, Rat 2 ((raw c r z).vol i)) ∧ (∀ i, Rat 3 ((raw c r z).rot i)) := by
  let p := config c r z
  have g := rat_quadratic c r z
  obtain ⟨a,b,d⟩ := (g.trunc 3).shift
  have e := rat_numerator c r z 3 g
  have v := (rat_arc c r z g).trunc 3
  have H := a.outer b (c:=fun n => n) (by
    intro n u hu
    change min (u+1-1) 1 + min (n-u+1-1) 1 ≤ n
    omega)
  obtain ⟨l,m,_⟩ := (((e.scalar (invM4 p) cap_mono).trunc (3+1)).up cap_le).shift
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · exact (e.inner (d.up pos_le) 3 i.val 2 cap_sum).sub (Rat.fixed _)
  · exact (e.inner v 3 i.val 2 cap_sum).sub (Rat.fixed _)
  · exact ((v.up cap_le).inner H 2 i.val 2 (by intro u hu; omega)).sub (Rat.fixed _)
  · have le : ∀ u ≤ 2, u+1 + posWt (2-u+1) ≤ 3 := by intro u hu; unfold posWt; omega
    exact ((l.inner b 2 i.val 3 le).sub (m.inner a 2 i.val 3 le)).sub (Rat.fixed _)

theorem rat_cf : RVec 0 (cf c r z).BX ∧ RVec 0 (cf c r z).BY := by
  let p := config c r z
  have zero : RSeries posWt (pos p (emptyPos 2) (emptyPos 3)) := rat_pos (rat_empty 2)
  have a := ((rat_numerator c r z 2 zero).scalar (invM p) cap_mono).trunc 2
  exact ⟨a 1 0,a 1 1⟩

end QSR.Integration.Ord.JetWeight
