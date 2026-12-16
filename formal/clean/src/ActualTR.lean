import RawTR
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTR
open FaceZ





open CommonTQ Series0ax Labels0au
variable {F : Type} [Field F] [CharZero F]
variable {σ : ℕ→F} {d0 : Vec}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000000
set_option maxRecDepth 360000

theorem base (σ : ℕ→F) : Input σ PackT.Data.atom := PackT.Correct.atom _

theorem seq_ok {k : ℕ} {b : ℕ→F} {c : PackT.Data} (u : Input σ d0)
    (start : PackT.Correct σ (b 0) c) (same : ∀ i, 0 < i → i ≤ 5 → b i=σ (i+k)) :
    Fit σ b (seq d0 k c) := by
  intro i
  rw [seq]
  split
  · next e => exact e.symm ▸ start
  · next e =>
    split
    · next f => rw [same i (Nat.pos_of_ne_zero e) f];exact u _
    · intro h;exact False.elim (Bool.false_ne_true h)

variable {L v u0 x t : ℕ→F} {D z : F}

theorem getRows (g : Laws L v u0 x t D (-57904/3711) z)
    (na : L 2≠0) (nb : L 3≠0) (u : Input (slot L v u0 x t D) d0) :
    Rows (slot L v u0 x t D) d0 := by
  let σ := slot L v u0 x t D
  have nz : basis σ≠0 := mul_ne_zero na nb
  have lc : ∀ i, 2 ≤ i → i ≤16 → PackT.Correct σ (L i) (labR d0 i) := by
    intro i lo hi
    interval_cases i
    · exact u 0
    · exact u 2
    · exact u 1
    · exact u 3
    · exact u 4
    · exact u 5
    · exact u 6
    · exact u 7
    · exact u 8
    · exact u 9
    · exact u 10
    · exact u 11
    · exact u 12
    · exact u 13
    · exact u 14

  have cv : Fit σ v (aV d0) := by
    apply seq_ok u
    · rw [g.v0];simpa only [Nat.cast_one] using PackT.Correct.lit σ 1
    intro i lo hi
    interval_cases i <;> rfl
  have cu : Fit σ u0 (aU d0) := by
    apply seq_ok u
    · rw [g.u0]
      have h := run_correct (τ:=σ) nz u (.div (.neg (.lit 57904)) (.lit 3711))
      change PackT.Correct σ (-((57904:ℕ):F)/((3711:ℕ):F)) _ at h
      simpa only [Nat.cast_ofNat] using h
    intro i lo hi
    interval_cases i <;> rfl
  have cx : Fit σ x (aX d0) := by
    apply seq_ok u
    · rw [g.x0];simpa only [Nat.cast_one] using (PackT.Correct.lit σ 1).neg
    intro i lo hi
    interval_cases i <;> rfl
  have ct : Fit σ t (aT d0) := by
    apply seq_ok u
    · exact u 15
    intro i lo hi
    interval_cases i <;> rfl
  have ok := vectorize_ok nz (chart_ok nz lc cv cu cx ct)
  have rv := projV_ok nz lc cv cu ct
  have ru := projU_ok nz cv cu cx
  have rR := ok exactR
  have rH := ok exactH
  have rG := ok exactG
  have d : Fit σ (tailShape u0 D) (boxF (aU d0) (d0 16)) :=
    (((Fit.time σ).pw nz 3).conv (cu.pw nz 2) nz).conv (make (u 16)) nz
  have rF := (ok exactF).plus d nz
  rw [g.sp] at rv
  rw [g.mt] at ru
  rw [g.R] at rR
  rw [g.H] at rH
  refine ⟨rv,ru,rR,rH,?_,?_⟩
  · intro n hn
    have p := rG n
    rw [g.G n hn] at p
    exact p
  intro n hn
  have p := rF n
  rw [g.F3 n hn] at p
  exact p

end CommonTR
end QSR.Integration.Ord.AxisField.Lower
