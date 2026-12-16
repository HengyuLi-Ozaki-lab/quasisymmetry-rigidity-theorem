import DiffData55
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Pack
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 9000
variable {F : Type} [Field F] {σ : ℕ → F}

namespace Raw
variable {p : Raw} {b i j : ℕ} {c : ℤ}

theorem part_cap (h : p.cap b) (lt : b+1 < 65536) (mem : j ∈ active55) :
    (p.part j).cap (b+1) := by
  induction p with
  | nil => trivial
  | node i c p ih =>
    change cap _ (if digit i j == 0 then p.part j else node (replace55 i j)
      (c*(digit i j:ℤ)) (p.part j))
    split
    · exact ih h.2
    · next ne => exact ⟨good_replace h.1 lt mem (fun e => ne (beq_iff_eq.mpr e)),ih h.2⟩

theorem collect_cap (h : p.cap b) (lt : b+1 < 65536) (l : List ℕ) (sub : l ⊆ active55) :
    (p.collect l).cap (b+1) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    exact plus_cap (part_cap h lt (sub (List.mem_cons_self ..)))
      (ih (fun _ mem => sub (List.mem_cons_of_mem i mem)))

theorem part_node (σ : ℕ → F) (i : ℕ) (c : ℤ) (p : Raw) (j : ℕ) :
    meaning σ ((node i c p).part j) =
    (c:F) * ((digit i j:F)*value σ (replace55 i j)) + meaning σ (p.part j) := by
  change meaning σ (if digit i j == 0 then p.part j else node (replace55 i j)
    (c*(digit i j:ℤ)) (p.part j)) = _
  split
  · next e => simp [beq_iff_eq.mp e]
  · rw [mn,Int.cast_mul,Int.cast_natCast,mul_assoc]

theorem collect_node (σ : ℕ → F) (i : ℕ) (c : ℤ) (p : Raw) (l : List ℕ) :
    meaning σ ((node i c p).collect l) =
    (c:F) * (l.map (fun j => (digit i j:F)*value σ (replace55 i j))).sum +
      meaning σ (p.collect l) := by
  induction l with
  | nil =>
    change (0:F) = (c:F)*0+0
    ring
  | cons j l ih =>
    change meaning σ (((node i c p).part j).plus ((node i c p).collect l)) =
      _ + meaning σ ((p.part j).plus (p.collect l))
    rw [plus_spec,plus_spec,part_node,ih,List.map_cons,List.sum_cons]
    ring

open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

theorem collect_spec (hp : p.cap b) (lt : b+1 < 65536) (cl : p.clean = true) :
    meaning (symbol55 h r) (p.collect active55) = δ (meaning (symbol55 h r) p) := by
  induction p with
  | nil =>
    have e (l : List ℕ) : nil.collect l = nil := by
      induction l with
      | nil => rfl
      | cons _ _ ih => exact ih
    rw [e]
    exact (map_zero δ).symm
  | node i c p ih =>
    change (digit i 34 == 0 && digit i 35 == 0 && p.clean) = true at cl
    simp only [Bool.and_eq_true,beq_iff_eq] at cl
    rw [collect_node,← value_deriv h r hp.1 lt cl.1.1 cl.1.2,ih hp.2 cl.2,mn,map_add,
      Derivation.leibniz,Derivation.map_intCast,smul_eq_mul,smul_eq_mul,mul_zero,add_zero]
end Raw

end QSR.Integration.Ord.AxisField.Lower.Pack
