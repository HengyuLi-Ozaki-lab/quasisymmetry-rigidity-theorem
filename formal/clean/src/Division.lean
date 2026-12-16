import TensorBridge
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Division by the chart density, including the top magnetic layer -/

noncomputable section
namespace QSR.Projection.Gauged

variable {K ι : Type*} [Field K] {c : Params K ι} {d n : ℕ}
    {P : ι → Series (Vec K)} {s : ι} {r : Position K ι d}
    {M : Series K} {N B : Series (Vec K)} {common : ℕ → K}

def invM4 (c : Params K ι) : Series K :=
  let h := term 0 0 1 - density c
  let sq := conv (· * ·) h h
  invM c + conv (· * ·) (conv (· * ·) sq h) h

def divided (c : Params K ι) (d : ℕ) (P : ι → Series (Vec K)) (s : ι) :=
  restrict (d+1) (conv scale (invM4 c) (numerator c d P s))

open Finset

private theorem reassoc {G : Type*} [AddCommMonoid G] (f : ℕ → ℕ → ℕ → G) (n : ℕ) :
    (∑ h ∈ range (n+1), ∑ j ∈ range (h+1), f j (h-j) (n-h)) =
      ∑ j ∈ range (n+1), ∑ i ∈ range (n-j+1), f j i (n-j-i) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>

    conv_lhs => rw [sum_range_succ']
    conv_rhs => rw [sum_range_succ']
    simp only [sum_range_one, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    have aux (h : ℕ) :
        (∑ j ∈ range (h+1+1), f j (h+1-j) (n-h)) =
        (∑ j ∈ range (h+1), f (j+1) (h-j) (n-h)) + f 0 (h+1) (n-h) := by
      rw [sum_range_succ']
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    simp_rw [aux]
    rw [sum_add_distrib, add_assoc, ih (fun j i m => f (j+1) i m)]
    congr 1
    rw [sum_range_succ' (n := n+1)]
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    simp
private theorem scalar_comm (u v : Series K) :
    conv (· * ·) u v = conv (· * ·) v u := by
  funext n i
  unfold conv
  conv_lhs => rw [← sum_range_reflect]
  apply sum_congr rfl
  intro h hh
  have he : n-(n+1-1-h)=h := by
    have := mem_range.mp hh
    omega
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  have hj' : i-(i+1-1-j)=j := by
    have := mem_range.mp hj
    omega
  rw [he, hj']
  exact mul_comm _ _

private theorem action_assoc (u v : Series K) (W : Series (Vec K)) :
    conv scale (conv (· * ·) u v) W = conv scale u (conv scale v W) := by
  funext n i
  have eq (x : K) (y : Vec K) : scale x y = x • y := rfl
  unfold conv
  simp only [eq, sum_smul, smul_sum, mul_smul]
  let F := fun x y z : ℕ => ∑ j ∈ range (i+1), ∑ k ∈ range (i-j+1),
    u x j • v y k • W z (i-j-k)
  trans ∑ h ∈ range (n+1), ∑ x ∈ range (h+1), F x (h-x) (n-h)
  · apply sum_congr rfl
    intro h _
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    exact reassoc (fun j k l => u x j • v (h-x) k • W (n-h) l) i
  · rw [reassoc F n]
    apply sum_congr rfl
    intro x _
    exact sum_comm

private theorem mul_unit (u : Series K) :
    conv (· * ·) u (term 0 0 1) = u := by
  rw [scalar_comm]
  funext n i
  unfold conv
  rw [sum_eq_single 0]
  · rw [sum_eq_single 0]
    · simp [term]
    · intro j _ hj
      simp [term, hj]
    · simp
  · intro h _ hh
    simp [term, hh]
  · simp

private theorem mul_add_series (u v w : Series K) :
    conv (· * ·) (u+v) w = conv (· * ·) u w + conv (· * ·) v w := by
  funext n i
  simp [conv, add_mul, sum_add_distrib]

private theorem mul_sub_series (u v w : Series K) :
    conv (· * ·) u (v-w) = conv (· * ·) u v - conv (· * ·) u w := by
  funext n i
  simp [conv, mul_sub, sum_sub_distrib]

private def pw (c : Params K ι) : ℕ → Series K
  | 0 => term 0 0 1 - density c
  | n+1 => conv (· * ·) (pw c n) (term 0 0 1 - density c)

private theorem pw_zero (m : ℕ) (h : n ≤ m) (i : ℕ) : pw c m n i = 0 := by
  induction m generalizing n i with
  | zero =>
    have he : n = 0 := by omega
    subst n
    simp [pw, density, term, form]
  | succ m ih =>
    unfold pw conv
    apply sum_eq_zero
    intro a ha
    have := mem_range.mp ha
    apply sum_eq_zero
    intro b _
    by_cases hb : a ≤ m
    · simp [ih hb]
    · have he : n - a = 0 := by omega
      simp [he, density, term, form]

private theorem pw_cancel (c : Params K ι) (m : ℕ) :
    conv (· * ·) (pw c m) (density c) = pw c m - pw c (m+1) := by
  rw [show pw c (m+1) = conv (· * ·) (pw c m) (term 0 0 1 - density c) by rfl, mul_sub_series, mul_unit, sub_sub_cancel]

private theorem inv3_exact (c : Params K ι) :
    conv (· * ·) (invM c) (density c) = term 0 0 1 - pw c 3 := by
  change conv (· * ·) (term 0 0 1 + pw c 0 + pw c 1 + pw c 2) (density c) = _
  rw [mul_add_series, mul_add_series, mul_add_series, pw_cancel, pw_cancel, pw_cancel,
    scalar_comm (term 0 0 1), mul_unit, show pw c 0 = term 0 0 1 - density c by rfl]
  abel

private theorem inv4_exact (c : Params K ι) :
    conv (· * ·) (invM4 c) (density c) = term 0 0 1 - pw c 4 := by
  change conv (· * ·) (invM c + pw c 3) (density c) = _
  rw [mul_add_series, inv3_exact, pw_cancel]
  abel

theorem invM_through_three (c : Params K ι) (hn : n ≤ 3) (i : ℕ) :
    conv (· * ·) (density c) (invM c) n i = term 0 0 1 n i := by
  rw [scalar_comm, inv3_exact]
  simp [pw_zero 3 hn]

theorem invM4_through_four (c : Params K ι) (hn : n ≤ 4) (i : ℕ) :
    conv (· * ·) (density c) (invM4 c) n i = term 0 0 1 n i := by
  rw [scalar_comm, inv4_exact]
  simp [pw_zero 4 hn]

private theorem conv_match {A Z U : Type*} [AddCommMonoid U] {p p' : Series A}
    {q q' : Series Z} (pair : A → Z → U)
    (hp : ∀ a, a ≤ n → ∀ b, p a b = p' a b)
    (hq : ∀ a, a ≤ n → ∀ b, q a b = q' a b) (i : ℕ) :
    conv pair p q n i = conv pair p' q' n i := by
  apply sum_congr rfl
  intro a ha
  have := mem_range.mp ha
  apply sum_congr rfl
  intro b _
  rw [hp a (by omega), hq (n-a) (by omega)]

theorem divided_below (hd : d ≤ 4) (hn : n < d) (i : ℕ) :
    divided c d P s n i = magnetic c d P s n i := by
  unfold divided magnetic restrict
  simp only [hn, Nat.lt_succ_of_lt hn, true_and]
  congr 1
  apply conv_match scale _ (by intros; rfl)
  intro a ha b
  change (invM c + pw c 3) a b = _
  simp [pw_zero 3 (show a ≤ 3 by omega)]

private theorem action_cancel (A C : Series K) (W : Series (Vec K))
    (h : ∀ a, a ≤ n → ∀ b, conv (· * ·) A C a b = term 0 0 1 a b) (i : ℕ) :
    conv scale A (conv scale C W) n i = W n i := by
  rw [← action_assoc, conv_match scale h (q := W) (q' := W) (by intros; rfl)]
  unfold conv
  rw [sum_eq_single 0]
  · rw [sum_eq_single 0]
    · simp [term, scale]
    · intro j _ hj
      simp [term, hj, scale]
    · simp
  · intro a _ ha
    simp [term, ha, scale]
  · simp

private theorem magnetic_low {L : Series (Vec K)} (hd : d ≤ 4)
    (hm : ∀ n, n < d → ∀ j, M n j = density c n j)
    (he : ∀ n, n ≤ d → ∀ j, conv scale M B n j = N n j)
    (hl : Below N L d)
    (hn : n < d) (i : ℕ) :
    B n i = conv scale (invM4 c) L n i := by
  have h : ∀ a, a ≤ n → ∀ b, conv (· * ·) (invM4 c) (density c) a b = term 0 0 1 a b := by
    intro a ha b
    rw [scalar_comm, invM4_through_four c (by omega)]
  trans conv scale (invM4 c) (conv scale (density c) B) n i
  · exact (action_cancel _ _ _ h i).symm
  apply conv_match scale (by intros; rfl)
  intro a ha b
  rw [← hl.same a (by omega), ← he a (by omega)]
  apply conv_match scale _ (by intros; rfl)
  intro j hj k
  exact (hm j (by omega) k).symm

private theorem input_origin {L : Series (Vec K)} {x : Vec K}
    (hd : 0 < d) (hm : ∀ n, n < d → ∀ j, M n j = density c n j)
    (he : ∀ n, n ≤ d → ∀ j, conv scale M B n j = N n j)
    (hn : Change N L d 0 eT x) : B 0 0 = eT := by
  have ht := (he 0 (by omega) 0).trans hn.origin
  simpa [conv, hm 0 hd, density, form, term, scale] using ht

private theorem scale_common (x y : K) (z : Vec K) :
    scale (x+y) z - scale x z = scale y z := by
  simp [scale, add_mul]

private theorem scale_one (z : Vec K) : scale 1 z = z := by
  simp [scale]

/-- A general top-order division law. The common scalar in the new
denominator and numerator cancels without a condition on its value.
The degree-d contribution already yielded by the lower position layers
is retained even when the degree-d position vanishes. -/
theorem quotient_change {L : Series (Vec K)} {j : ℕ} {x : Vec K} {y : K}
    (hd : 0 < d) (hd' : d ≤ 4)
    (hm : ∀ n, n < d → ∀ j, M n j = density c n j)
    (ht : M d j = density c d j + y)
    (hz : ∀ j, j ≠ 0 → B 0 j = 0) (hb : B 0 0 = eT)
    (he : ∀ n, n ≤ d → ∀ j, conv scale M B n j = N n j)
    (hn : Change N L d j eT (x + scale y eT)) :
    Change B (conv scale (invM4 c) L) d j eT x := by
  have hl : Below B (conv scale (invM4 c) L) d :=
    ⟨fun _ hn' => magnetic_low hd' hm he hn.toBelow hn', hz⟩
  refine ⟨hl,hb,?_⟩
  have hden : Below M (density c) d := by
    refine ⟨hm,?_⟩
    intro a ha
    simp [hm 0 hd, density, term, form, ha]
  have hunit : M 0 0 = 1 := by simp [hm 0 hd, density, term, form]
  have hleft : ∀ a, a ≤ d → ∀ b,
      conv (· * ·) (density c) (invM4 c) a b = term 0 0 1 a b :=
    fun _ ha b => invM4_through_four c (le_trans ha hd') b
  have diff := conv_split scale (by simp [scale]) (by simp [scale]) hd hden hl j
  rw [he _ le_rfl, action_cancel _ _ _ hleft, hn.top, hunit, ht, hb,
    scale_common, scale_one, scale_one, add_comm x] at diff
  exact (add_left_cancel diff).symm

/-- The corrected baseline computes the full degree d of the physical
magnetic field before inserting the new position. The numerator, but
neither field column nor any compatibility row, is an input to this lemma. -/
theorem divided_change
    (hd : 2 ≤ d) (hd' : d ≤ 4)
    (hm : ∀ n, n < d → ∀ j, M n j = density c n j)
    (ht : ∀ j, j ≤ d → M d j = density c d j + common j)
    (hz : ∀ n, n ≤ d → ∀ j, n < j → B n j = 0)
    (he : ∀ n, n ≤ d → ∀ j, conv scale M B n j = N n j)
    (hn : ∀ j : Fin (d+1), Change N (numerator c d P s) d j.val eT
      (deltaB (frame c) r j.val s + scale (common j.val) eT))
    (j : Fin (d+1)) :
    Change B (divided c d P s) d j.val eT (deltaB (frame c) r j.val s) := by
  have hzero : ∀ i, i ≠ 0 → B 0 i = 0 :=
    fun i hi => hz 0 (by omega) i (by omega)
  have hb := input_origin (by omega : 0 < d) hm he (hn ⟨0,by omega⟩)
  have hu := quotient_change (by omega) hd' hm (ht j.val (by omega)) hzero hb he (hn j)
  refine ⟨⟨?_, hzero⟩, hb, ?_⟩
  · intro n hn' i
    by_cases hi : i ≤ n
    · simp [divided, restrict, hi, Nat.lt_succ_of_lt hn', hu.same n hn' i]
    · simp [divided, restrict, hi, hz n (by omega) i (by omega)]
  · simpa [divided, restrict, Nat.le_of_lt_succ j.isLt] using hu.top

end QSR.Projection.Gauged
