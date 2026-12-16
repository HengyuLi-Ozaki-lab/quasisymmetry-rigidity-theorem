import Assembly11

/-! Magnetic division with unit constant term. A new row is computed only
from strict lower rows and the matching numerator slot. No triangularity
or differential hypothesis is needed on the prescribed position or speed. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.FiveJet
open Four QSR.Projection.Gauged Finset
open QSR.Projection.Gauged.Taylor (Agree)

def cost (w : Step.Data) (B : Jets) (n i : ℕ) : Triple :=
  ∑ h ∈ range n, ∑ j ∈ range (i+1), scale (w.mass (h+1) j) (B (n-(h+1)) (i-j))

theorem cost_congr {B C : Jets} {n : ℕ} (w : Step.Data)
    (h : ∀ d, d < n → ∀ i, B d i = C d i) (i : ℕ) : cost w B n i = cost w C n i := by
  unfold cost
  refine sum_congr rfl fun k hk => sum_congr rfl fun j _ => ?_
  have := mem_range.mp hk
  rw [h (n-(k+1)) (by omega)]

theorem mass_slot (w : Step.Data) (B : Jets) (n i : ℕ) :
    conv scale w.mass B n i = cost w B n i + B n i := by
  unfold conv
  rw [sum_range_succ']
  change cost w B n i + _ = _
  congr 1
  rw [sum_range_succ']
  have z : ∀ j : ℕ, w.mass 0 (j+1) = 0 := fun j => w.mass_out _ (Nat.succ_ne_zero j)
  simp [z,w.mass_one,scale]

def rows (w : Step.Data) (N : Jets) : ℕ → Jets
  | 0 => 0
  | d+1 =>
    let B := rows w N d
    fun n i => if n = d then (if i ≤ n then N n i - cost w B n i else 0) else B n i

theorem rows_correct (w : Step.Data) (N : Jets) (d : ℕ) :
    ∀ n, n < d → ∀ i,
      rows w N d n i = if i ≤ n then N n i - cost w (rows w N d) n i else 0 := by
  induction d with
  | zero => exact fun n hn => (Nat.not_lt_zero n hn).elim
  | succ d ih =>
    intro n hn i
    have prev (k : ℕ) (hk : k < n) (j : ℕ) : rows w N (d+1) k j = rows w N d k j := by
      rw [rows]; simp only [if_neg (show k ≠ d by omega)]
    rw [cost_congr w prev i]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hn) with lt|eq
    · rw [rows]
      simp only [if_neg lt.ne]
      exact ih n lt i
    · subst n
      simp only [rows,if_true]

def magnetic (p : AtPoint) (w : Step.Data) (F V : Jets) : Jets :=
  rows w (Step.num p w F V) 6

theorem magnetic_slot (p : AtPoint) (w : Step.Data) (F V : Jets)
    (n : ℕ) (hn : n ≤ 5) (i : ℕ) (hi : i ≤ n) :
    magnetic p w F V n i = Step.num p w F V n i - cost w (magnetic p w F V) n i :=
  (rows_correct w _ 6 n (by omega) i).trans (if_pos hi)

theorem magnetic_ok (p : AtPoint) (w : Step.Data) (F V : Jets) :
    (∀ n, n ≤ 5 → ∀ j, n < j → magnetic p w F V n j = 0) ∧
    (∀ n, n ≤ 5 → ∀ j, j ≤ n →
      conv scale w.mass (magnetic p w F V) n j = Step.num p w F V n j) := by
  refine ⟨fun n hn j hj => (rows_correct w _ 6 n (by omega) j).trans (if_neg (not_le.mpr hj)),?_⟩
  intro n hn j hj
  rw [mass_slot,magnetic_slot p w F V n hn j hj,add_sub_cancel]

theorem field_unique {w : Step.Data} {B G : Jets} {d : ℕ}
    (outB : ∀ n, n ≤ d → ∀ j, n < j → B n j = 0)
    (outG : ∀ n, n ≤ d → ∀ j, n < j → G n j = 0)
    (eq : ∀ n, n ≤ d → ∀ j, j ≤ n → conv scale w.mass B n j = conv scale w.mass G n j) :
    Agree d B G := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro j
    by_cases hj : j ≤ n
    · have z := eq n hn j hj
      rw [mass_slot,mass_slot,cost_congr w (B:=B) (C:=G) (n:=n)
        (fun t ht => ih t ht (by omega))] at z
      exact add_left_cancel z
    · rw [outB n hn j (by omega),outG n hn j (by omega)]

theorem magnetic_unique (p : AtPoint) (w : Step.Data) (F V B : Jets) {d : ℕ} (hd : d ≤ 5)
    (outB : ∀ n, n ≤ d → ∀ j, n < j → B n j = 0)
    (eq : ∀ n, n ≤ d → ∀ j, j ≤ n → conv scale w.mass B n j = Step.num p w F V n j) :
    Agree d (magnetic p w F V) B := by
  have a := magnetic_ok p w F V
  exact field_unique (w:=w) (fun n hn => a.1 n (hn.trans hd)) outB fun n hn j hj =>
    (a.2 n (hn.trans hd) j hj).trans (eq n hn j hj).symm

end QSR.Integration.Ord.Lead.Perm.Body.FiveJet
