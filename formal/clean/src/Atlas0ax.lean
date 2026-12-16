import Vector0ax
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Series0ax
open PackT Taylor0av First0aw Labels0au
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 320000000
set_option maxRecDepth 240000
variable {E : Type} [_root_.Field E]
set_option linter.unusedSectionVars false
variable [CharZero E] {σ : ℕ→E} {a v w t : ℕ→E} {u V W T : Vec}

noncomputable def flux (k : ℕ) (u : Vec) : Vec :=
  fun n => if n=k then Z else
    if k<n then times (.lit (n-k)) (u n) else (times (.lit (k-n)) (u n)).neg

noncomputable def iterate (v : Vec) (k : ℕ) (u : Vec) : ℕ→Vec :=
  @Nat.rec (fun _ => Vec) u (fun i x => conv v (flux (i+k) x))

noncomputable def time : Vec := fun n => if n=1 then .lit 1 else Z
noncomputable def atlas (l v w t : Vec) (i : ℕ) : Vec :=
  if i=0 then time else if 2 ≤ i ∧ i≤16 then unit (l i) else
  if i=41 then w else if 42 ≤ i ∧ i<52 then iterate v 1 (neg v) (i-42) else
  if 52 ≤ i ∧ i<62 then iterate v 0 t (i-52) else fun _ => Z

noncomputable def diff (a : Vec) : Vec :=
  fun n => times (.lit (n+1)) (a (n+1))

noncomputable def shear (l v w t : Vec) : Vec :=
  minus (conv (atom 16) (conv v (diff w)))
  (minus (minus (neg (conv (atom 16) (plus (pw w 2) (conv (unit (l 2)) (unit (l 3))))))
    (conv (conv (conv (atom 4) (unit (l 2))) (minus (unit (l 4)) (conv (atom 2) t))) (pw time 2)))
    (conv (pw (unit (l 2)) 2) (pw (pw time 2) 2)))

theorem scalar (c : E) (a : ℕ→E) (n : ℕ) :
    Taylor0av.prod (sc c) a n = c*a n := by
  rw [Taylor0av.prod,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr n.succ_pos)]
  · simp [sc]
  · intro i _ ni
    rw [sc,if_neg ni,zero_mul]

theorem Fit.flux (p : Fit σ a u) (nz : basis σ≠0) (k : ℕ) :
    Fit σ (eul a-Taylor0av.prod (sc (k:E)) a) (Series0ax.flux k u) := by
  intro n
  rw [Pi.sub_apply,eul,scalar,← sub_mul,Series0ax.flux]
  split
  · next h => rw [h,sub_self,zero_mul];exact lit_z _
  · next ne =>
    split
    · next lt =>
      rw [← Nat.cast_sub lt.le]
      exact stimes nz (PackT.Correct.lit σ _) (p n)
    · next ge =>
      rw [← neg_sub,← Nat.cast_sub (le_of_not_gt ge),neg_mul]
      exact (stimes nz (PackT.Correct.lit σ _) (p n)).neg

theorem Fit.iterate (p : Fit σ v V) (q : Fit σ a u) (nz : basis σ≠0) (k i : ℕ) :
    Fit σ (track v k a i) (Series0ax.iterate V k u i) := by
  induction i with
  | zero => exact q
  | succ i ih => exact p.conv (ih.flux nz (i+k)) nz

theorem Fit.time (σ : ℕ→E) : Fit σ Taylor0av.shift Series0ax.time := by
  intro n
  rw [Taylor0av.shift,Series0ax.time]
  split
  · simpa only [Nat.cast_one] using PackT.Correct.lit σ 1
  · exact lit_z _

theorem Fit.diff (p : Fit σ a u) (nz : basis σ≠0) :
    Fit σ (Taylor0av.diff a) (Series0ax.diff u) := by
  intro n
  rw [Taylor0av.diff,← Nat.cast_one (R:=E),← Nat.cast_add]
  exact stimes nz (PackT.Correct.lit σ _) (p _)

theorem at_slot {l : ℕ→E} {L : Vec} (nz : basis σ≠0)
    (h : ∀ i, 2 ≤ i → i ≤ 16 → PackT.Correct σ (l i) (L i))
    (p : Fit σ v V) (q : Fit σ w W) (r : Fit σ t T) (i : ℕ) :
    Fit σ (assign l v w t i) (atlas L V W T i) := by
  rw [assign,atlas]
  split_ifs with a b
  · exact Fit.time _
  · exact make (h i b.1 b.2)
  · exact q
  · exact p.iterate p.neg nz _ _
  · exact p.iterate r nz _ _
  · exact fun n => lit_z σ

theorem shear_ok {l : ℕ→E} {L : Vec} (nz : basis σ≠0)
    (h : ∀ i, 2 ≤ i → i ≤ 16 → PackT.Correct σ (l i) (L i))
    (p : Fit σ v V) (q : Fit σ w W) (r : Fit σ t T) :
    Fit σ (ric l v w t) (shear L V W T) := by
  have a := make (h 2 (by decide) (by decide))
  have b := make (h 3 (by decide) (by decide))
  have f := make (h 4 (by decide) (by decide))
  have c := Fit.atom σ 16
  have d := Fit.atom σ 4
  have e := Fit.atom σ 2
  simp only [Nat.cast_ofNat] at c d e
  have s := (Fit.time σ).pw nz 2
  exact (c.conv (p.conv (q.diff nz) nz) nz).minus
    ((((c.conv ((q.pw nz 2).plus (a.conv b nz) nz) nz).neg.minus
      (((d.conv a nz).conv (f.minus (e.conv r nz) nz) nz).conv s nz) nz).minus
        ((a.pw nz 2).conv (s.pw nz 2) nz) nz)) nz

end QSR.Integration.Ord.AxisField.Lower.Series0ax
