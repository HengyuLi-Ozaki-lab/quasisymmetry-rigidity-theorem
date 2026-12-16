import Support0al
noncomputable section
namespace QSR.Integration.LiveSx.StepGp.Build
open QSR.Target QSR.LocalJet QSR.Physical QSR.Projection QSR.Projection.Gauged
open QSR.Projection.Gauged.Taylor
open Ord.Lead.Perm.Body (Jets)
open Ord.Lead.Perm.Body.Step (Tape)
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
variable {Ω : Set V} {B₀ : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
variable {r : Remaining} {l : Fin 5 → ℝ} {t : Tape (m.params r) l}
  {α : ℝ} {F V Z : m.interval → Jets}
variable (rec : Record m r t α F V Z)
variable (s : m.interval)

theorem read_nonpos (q : ℕ → ℕ → ℕ → Slot) (x : Jets) (n j i : ℕ)
    (head : x 0 0=eT) (out : n<j → x n j=0)
    (access : (q n j i).val t α F V Z s=comp (x n j) i) :
    Expr.read (nonpos q n j i) t α F V Z s=comp (x n j) i := by
  rw [nonpos]
  split
  next h =>
    obtain ⟨hn,hj⟩ := h
    subst n j
    rw [head,unit_read]
  rw [entry]
  split
  · exact access
  next h => rw [rlit,Nat.cast_zero,out (by omega),take_zero]

theorem read_mass (n j : ℕ) (hd : n≤4 ∨ j≤n) :
    Expr.read (scalar Slot.mass n j) t α F V Z s=t.U n j := by
  rw [scalar]
  split
  · rfl
  · rw [rlit,Nat.cast_zero,outM t (by omega) (by omega)]

theorem read_flux (n j : ℕ) (hd : n≤4 ∨ j≤n) :
    Expr.read (scalar Slot.flux n j) t α F V Z s=t.W n j := by
  rw [scalar]
  split
  · rfl
  · rw [rlit,Nat.cast_zero,outI t (by omega) (by omega)]

include rec
theorem read_position (n j i : ℕ) :
    Expr.read (position n j i) t α F V Z s=comp (F s n j) i := by
  rw [position]
  split
  next h => subst n;rw [rlit,Nat.cast_zero,rec.zero,take_zero]
  rw [entry]
  split
  · rfl
  · rw [rlit,Nat.cast_zero,rec.outF s n j (by omega),take_zero]

theorem read_velocity (n j i : ℕ) :
    Expr.read (velocity n j i) t α F V Z s=comp (V s n j) i :=
  read_nonpos s Slot.vel (V s) n j i (vel0 rec s) (rec.outV s n j) rfl

theorem read_surface (n j i : ℕ) :
    Expr.read (surface n j i) t α F V Z s=comp (quad F s n j) i :=
  read_nonpos s Slot.area (quad F s) n j i (quad0 rec s) (quad_gap rec s) rfl

theorem read_magnetic (n j i : ℕ) :
    Expr.read (magnetic n j i) t α F V Z s=comp (Z s n j) i :=
  read_nonpos s Slot.mag (Z s) n j i (mag0 rec s) (rec.outZ s n j) rfl

theorem read_numerator (n j i : ℕ) (hd : n≤4 ∨ j≤n) :
    Expr.read (numerator n j i) t α F V Z s=comp (StepGp.src t F V s n j) i :=
  read_nonpos s Slot.num (StepGp.src t F V s) n j i (src0 rec s)
    (fun hj => src_gap rec s (by omega) hj) rfl

end QSR.Integration.LiveSx.StepGp.Build
