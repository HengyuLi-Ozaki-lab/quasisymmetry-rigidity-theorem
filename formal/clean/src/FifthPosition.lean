import FifthParts
import FifthSparseEnv

/-! The candidate in the actual conic variables. The first four degrees
are exactly the previously verified table. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.FiveJet
open Four Four.Sparse QSR.Target QSR.LocalJet

def pos5 (E : Env) (c M u v : ℝ) (j : ℕ) : Triple :=
  let b := block5 j
  (b.1.pos E c M u v,b.2.1.pos E c M u v,b.2.2.pos E c M u v)

def rate5 (E : Env) (c M u v : ℝ) (j : ℕ) : Triple :=
  let b := block5 j
  (b.1.rate E c M u v,b.2.1.rate E c M u v,b.2.2.rate E c M u v)

def pos (p : AtPoint) (z : High) (e : Extra) : Jets := fun n j =>
  if n = 5 then pos5 (env5 p.c p.M p.t 0 0 z e) p.c p.M (p.x^2) p.y j
  else locF p z n j

def rate (p : AtPoint) (z : High) (e : Extra) : Jets := fun n j =>
  if n = 5 then rate5 (env5 p.c p.M p.t 0 0 z e) p.c p.M (p.x^2) p.y j
  else locD p z n j

def motion (p : AtPoint) (z : High) (e : Extra) : Jets := flow3 p (pos p z e) (rate p z e)

theorem pos_out (p : AtPoint) (z : High) (e : Extra) (n j : ℕ) (h : n < j) : pos p z e n j = 0 := by
  by_cases hn : n = 5
  · obtain ⟨k,rfl⟩ : ∃ k, j = k+6 := ⟨j-6,by omega⟩
    simp [pos,hn,pos5,block5,Part.pos,horner]
  · exact (if_neg hn).trans (outF p z n j h)

theorem rate_out (p : AtPoint) (z : High) (e : Extra) (n j : ℕ) (h : n < j) : rate p z e n j = 0 := by
  by_cases hn : n = 5
  · obtain ⟨k,rfl⟩ : ∃ k, j = k+6 := ⟨j-6,by omega⟩
    simp [rate,hn,rate5,block5,Part.rate,horner,slopeH]
  · exact (if_neg hn).trans (outD p z n j h)

theorem motion_out (p : AtPoint) (z : High) (e : Extra) (n j : ℕ) (h : n < j) :
    motion p z e n j = 0 := by
  simp [motion,flow3,show j ≠ 0 by omega,pos_out p z e n j h,rate_out p z e n j h,AtPoint.conn]

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem position_rate (h : Ready u m) (pin : Pivot.PinneyCase m) (z : High) (e : Extra)
    (s : ℝ) (n j : ℕ) :
    HasDerivAt (fun t => pos (atTime h pin t) z e n j) (rate (atTime h pin s) z e n j) s := by
  by_cases hn : n = 5
  · simp only [pos,rate,if_pos hn,time_square]
    let E := env5 (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) 0 0 z e
    have d (b : Part) := b.derivative pin E s
    exact (d (block5 j).1).prodMk ((d (block5 j).2.1).prodMk (d (block5 j).2.2))
  · simp only [pos,rate,if_neg hn]
    exact local_rate h pin z s n j

end QSR.Integration.Ord.Lead.Perm.Body.FiveJet
