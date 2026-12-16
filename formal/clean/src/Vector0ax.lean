import Exit0ax
import Code0au
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Series0ax
open PackT Taylor0av First0aw Labels0au
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 320000000
set_option maxRecDepth 240000
variable {E : Type} [_root_.Field E]

abbrev Vec := ℕ→PackT.Data
set_option linter.unusedSectionVars false
variable [CharZero E] {σ : ℕ→E}
variable {x y : E} {a b : ℕ→E} {u v : Vec} {e f : PackT.Data}

noncomputable def Z : PackT.Data := .lit 0

noncomputable def sum (e f : PackT.Data) : PackT.Data :=
  if zeroCheck e then f else if zeroCheck f then e else e.plus f

noncomputable def times (e f : PackT.Data) : PackT.Data :=
  if zeroCheck e then Z else if zeroCheck f then Z else e.mul f

noncomputable def unit (h : PackT.Data) : Vec := fun n => if n=0 then h else Z
noncomputable def atom (n : ℕ) : Vec := unit (.lit n)
noncomputable def plus (u v : Vec) : Vec := fun n => sum (u n) (v n)
noncomputable def neg (u : Vec) : Vec := fun n => (u n).neg
noncomputable def minus (u v : Vec) : Vec := plus u (neg v)
noncomputable def conv (u v : Vec) (n : ℕ) : PackT.Data :=
  Nat.rec Z (fun i p => sum p (times (u i) (v (n-i)))) (n+1)
noncomputable def pw (u : Vec) : ℕ→Vec :=
  @Nat.rec (fun _ => Vec) (atom 1) (fun _ p => conv p u)

def Fit (σ : ℕ→E) (a : ℕ→E) (u : Vec) := ∀ n, PackT.Correct σ (a n) (u n)

theorem lit_z (σ : ℕ→E) : PackT.Correct σ 0 Z := by
  simpa only [Nat.cast_zero] using PackT.Correct.lit σ 0

theorem ssum (nz : basis σ≠0) (ex : PackT.Correct σ x e) (fy : PackT.Correct σ y f) :
    PackT.Correct σ (x+y) (sum e f) := by
  unfold sum
  split_ifs with h g
  · rw [zero_spec ex nz h,zero_add];exact fy
  · rw [zero_spec fy nz g,add_zero];exact ex
  · exact ex.plus fy

theorem stimes (nz : basis σ≠0) (ex : PackT.Correct σ x e) (fy : PackT.Correct σ y f) :
    PackT.Correct σ (x*y) (times e f) := by
  unfold times
  split_ifs with h g
  · rw [zero_spec ex nz h,zero_mul];exact lit_z _
  · rw [zero_spec fy nz g,mul_zero];exact lit_z _
  · exact ex.mul fy

theorem make (ex : PackT.Correct σ x e) : Fit σ (sc x) (unit e) := by
  intro n
  rw [sc,unit]
  split
  · exact ex
  · exact lit_z _

theorem Fit.atom (σ : ℕ→E) (n : ℕ) : Fit σ (sc (n:E)) (Series0ax.atom n) :=
  make (PackT.Correct.lit σ n)

theorem Fit.plus (x : Fit σ a u) (y : Fit σ b v) (nz : basis σ≠0) :
    Fit σ (a+b) (Series0ax.plus u v) := fun n => ssum nz (x n) (y n)
theorem Fit.neg (x : Fit σ a u) : Fit σ (-a) (Series0ax.neg u) := fun n => (x n).neg
theorem Fit.minus (x : Fit σ a u) (y : Fit σ b v) (nz : basis σ≠0) :
    Fit σ (a-b) (Series0ax.minus u v) := by
  rw [sub_eq_add_neg];exact x.plus y.neg nz

theorem Fit.conv (x : Fit σ a u) (y : Fit σ b v) (nz : basis σ≠0) :
    Fit σ (Taylor0av.prod a b) (Series0ax.conv u v) := by
  intro n
  unfold Taylor0av.prod Series0ax.conv
  generalize n+1=m
  induction m with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty]
    exact lit_z _
  | succ m ih =>
    rw [Finset.sum_range_succ]
    exact ssum nz ih (stimes nz (x m) (y (n-m)))

theorem Fit.pw (x : Fit σ a u) (nz : basis σ≠0) (n : ℕ) :
    Fit σ (Taylor0av.power a n) (Series0ax.pw u n) := by
  induction n with
  | zero =>
    change Fit σ (sc 1) (Series0ax.atom 1)
    simpa only [Nat.cast_one] using Fit.atom σ 1
  | succ n ih => exact ih.conv x nz

noncomputable def evaluate (g : ℕ→Vec) : Term55→Vec :=
  @Term55.rec (fun _ => Vec) g atom (fun _ _ => plus) (fun _ _ => conv)
    (fun _ => neg) (fun _ _ _ => .bad) (fun _ _ _ => .bad) (fun _ _ => minus)
    (fun _ _ _ _ _ => .bad) (fun _ n p => pw p n)

theorem evaluate_ok {g : ℕ→Vec} {r : ℕ→ℕ→E}
    (nz : basis σ≠0) (h : ∀ i, Fit σ (r i) (g i)) (t : Term55) :
    Fit σ (series r t) (evaluate g t) := by
  induction t with
  | atom i => exact h i
  | lit n => exact Fit.atom _ _
  | add _ _ u v => exact u.plus v nz
  | sub _ _ u v => exact u.minus v nz
  | neg _ u => exact u.neg
  | mul _ _ u v => exact u.conv v nz
  | pow _ n u => exact u.pw nz n
  | inv | div | der => intro _ h;exact False.elim (Bool.false_ne_true h)

end QSR.Integration.Ord.AxisField.Lower.Series0ax
