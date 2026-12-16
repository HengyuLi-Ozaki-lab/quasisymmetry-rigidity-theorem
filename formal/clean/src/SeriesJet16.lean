import SeriesVec16
import Base16
import DRat16

/-! The actual formal derivative and the empty/filled lower series.
The prescribed fourth derivative is constant and may have either sign. -/
noncomputable section
namespace QSR.Integration.Ord.JetRat
open QSR.Projection QSR.Projection.Gauged Lead

variable (c : Coeff) (r : Remaining) (z : Pair)

theorem rat_arc {q : Jet → Series (Vec ℝ)} (a : RSeries q) :
    RSeries (arc (config c r z) q) := by
  intro n j
  by_cases hn : n = 0
  · simp only [arc,hn,if_true]
    exact RVec.const _
  have g := a n j
  have dx := g.fst.formal (z:=z)
  have dy := g.snd.formal (z:=z)
  have dz := g.thd.formal (z:=z)
  simp only [arc,hn,if_false]
  exact ⟨dx.sub (Rat.k.mul g.snd),(dy.add (Rat.k.mul g.fst)).sub ((rat_tau c).mul g.thd),
    dz.add ((rat_tau c).mul g.snd)⟩

theorem rat_numerator {q : Jet → Series (Vec ℝ)} (l : ℕ) (a : RSeries q) :
    RSeries (numerator (config c r z) l q) := by
  let p := config c r z
  have vel := RSeries.scalar (current p) ((rat_arc c r z a).trunc l)
  have spin := (a.trunc l).angular p
  exact fun n i => (vel n i).add (spin n i)

theorem rat_quadratic : RSeries (pos (config c r z) (quadratic c) (emptyPos 3)) := by
  have t (i : Fin 3) : Rat ((quadratic c).t i) := rat_pos_t c i
  have u (i : Fin 3) : Rat ((quadratic c).u i) := rat_pos_u c i
  have v (i : Fin 2) : Rat ((quadratic c).v i) := rat_pos_v c i
  have bin (i : ℕ) : Rat (vCoeff (quadratic c) i) := by
    cases i with
    | zero => exact rat_middle c
    | succ i => exact rat_atY v i
  apply rat_pos
  intro i
  exact ⟨rat_atY t i,rat_atY u i,bin i⟩

theorem rat_raw :
    (∀ i, Rat ((raw c r z).rad i)) ∧ (∀ i, Rat ((raw c r z).lng i)) ∧
    (∀ i, Rat ((raw c r z).vol i)) ∧ (∀ i, Rat ((raw c r z).rot i)) := by
  let p := config c r z
  have g := rat_quadratic c r z
  obtain ⟨a,b,d⟩ := (g.trunc 3).shift
  have e := rat_numerator c r z 3 g
  have v := (rat_arc c r z g).trunc 3
  have h1 := e.inner d
  have h2 := e.inner v
  have h3 := v.inner (a.outer b)
  obtain ⟨l,m,_⟩ := ((e.scalar (invM4 p)).trunc (3+1)).shift
  have h4 := l.inner b
  have h5 := m.inner a
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · exact (h1 3 i.val).sub (Rat.const _)
  · exact (h2 3 i.val).sub (Rat.const _)
  · exact (h3 (3-1) i.val).sub (Rat.const _)
  · exact ((h4 (3-1) i.val).sub (h5 (3-1) i.val)).sub (Rat.const _)

theorem rat_cf : RVec (cf c r z).BX ∧ RVec (cf c r z).BY := by
  let p := config c r z
  have zero : RSeries (pos p (emptyPos 2) (emptyPos 3)) := rat_pos (rat_empty 2)
  have a := ((rat_numerator c r z 2 zero).scalar (invM p)).trunc 2
  exact ⟨a 1 0,a 1 1⟩

end QSR.Integration.Ord.JetRat
