import Projection
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Top-degree insertion in a tensor convolution -/
noncomputable section
namespace QSR.Projection.Gauged

variable {A B C : Type*} [Zero A] [Zero B] [AddCommGroup C]
variable {n i : ℕ}

/-- Common lower orders and a homogeneous zeroth part.
Indices past the Y degree are represented by zeros. -/
structure Below {A : Type*} [Zero A] (p q : Series A) (n : ℕ) : Prop where
  same : ∀ h, h < n → ∀ j, p h j = q h j
  axis : ∀ j, j ≠ 0 → p 0 j = 0

/-- Endpoint differences are the only terms of the change. No assumption
on the middle jets beyond equality, or on either higher tail. -/
theorem conv_split (pair : A → B → C) (hl : ∀ b, pair 0 b = 0)
    (hr : ∀ a, pair a 0 = 0) {p u : Series A} {q v : Series B}
    (hn : 0 < n) (hp : Below p u n) (hq : Below q v n) (i : ℕ) :
    conv pair p q n i - conv pair u v n i =
      (pair (p n i) (q 0 0) - pair (u n i) (q 0 0)) +
      (pair (p 0 0) (q n i) - pair (p 0 0) (v n i)) := by
  let X := pair (p n i) (q 0 0) - pair (u n i) (q 0 0)
  let Y := pair (p 0 0) (q n i) - pair (p 0 0) (v n i)
  unfold conv
  rw [← Finset.sum_sub_distrib]
  trans ∑ h ∈ Finset.range (n+1), ((if h = n then X else 0) + (if h = 0 then Y else 0))
  · apply Finset.sum_congr rfl
    intro h hh
    have hm := Finset.mem_range.mp hh
    rw [← Finset.sum_sub_distrib]
    by_cases he : h = n
    · subst h
      rw [Finset.sum_eq_single i]
      · simp [X, Nat.ne_of_gt hn, ← hq.same 0 hn]
      · intro j hj hne
        have hj' := Finset.mem_range.mp hj
        have hj0 : i - j ≠ 0 := by omega
        simp [← hq.same 0 hn, hq.axis _ hj0, hr]
      · simp
    by_cases hz : h = 0
    · subst h
      rw [Finset.sum_eq_single 0]
      · simp [Y, he, ← hp.same 0 hn]
      · intro j _ hne
        simp [← hp.same 0 hn, hp.axis _ hne, hl]
      · simp
    · have hp' := hp.same h (by omega)
      have hq' := hq.same (n-h) (by omega)
      simp [hp', hq', he, hz]
  · simp [Finset.sum_add_distrib, Finset.sum_ite_eq', X, Y]

theorem conv_lower (pair : A → B → C) (hl : ∀ b, pair 0 b = 0)
    (hr : ∀ a, pair a 0 = 0) {p u : Series A} {q v : Series B}
    (hp : Below p u n) (hq : Below q v n) :
    Below (conv pair p q) (conv pair u v) n := by
  constructor
  · intro h hh j
    apply Finset.sum_congr rfl
    intro r hr'
    have := Finset.mem_range.mp hr'
    simp [hp.same r (by omega), hq.same (h-r) (by omega)]
  · intro j hj
    simp only [conv, Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
    apply Finset.sum_eq_zero
    intro r _
    by_cases he : r = 0
    · subst r
      simp [hq.axis _ hj, hr]
    · simp [hp.axis _ he, hl]

variable {K ι : Type*} [Field K]

structure Change (p q : Series (Vec K)) (n i : ℕ) (a e : Vec K) : Prop extends Below p q n where
  origin : p 0 0 = a
  top : p n i - q n i = e

variable {p q u v : Series (Vec K)} {a b x y : Vec K}

theorem dot_split (hn : 0 < n)
    (hp : Change p u n i a x) (hq : Change q v n i b y) :
    conv dot p q n i - conv dot u v n i = dot x b + dot a y := by
  rw [conv_split dot (by simp [dot]) (by simp [dot]) hn hp.toBelow hq.toBelow,
    hp.origin, hq.origin, ← hp.top, ← hq.top]
  simp [dot]
  ring

theorem cross_split (hn : 0 < n)
    (hp : Change p u n i a x) (hq : Change q v n i b y) :
    Change (conv cross p q) (conv cross u v) n i (cross a b) (cross x b + cross a y) := by
  have hl : ∀ z : Vec K, cross 0 z = 0 := by intro z; simp [cross]
  have hr : ∀ z : Vec K, cross z 0 = 0 := by intro z; simp [cross]
  refine ⟨conv_lower cross hl hr hp.toBelow hq.toBelow, ?_, ?_⟩
  · simp [conv, hp.origin, hq.origin]
  · rw [conv_split cross hl hr hn hp.toBelow hq.toBelow, hp.origin,
      hq.origin, ← hp.top, ← hq.top]
    simp [cross]
    exact ⟨by ring,by ring,by ring⟩

variable {d : ℕ} {f : Frame K ι} {r : Position K ι d} {s : ι}

theorem radial_split (hd : 0 < d) {j : Fin (d+1)}
    {z : Vec K} (hn : Change p u d j.val eT z)
    (hr : Change q v d j.val 0 (scale d (posVec r s j.val))) :
    conv dot p q d j.val - conv dot u v d j.val = radEnd r j s := by
  rw [dot_split hd hn hr]
  simp [radEnd, dot]

theorem longitudinal_split (hd : 0 < d) {j : Fin (d+1)}
    (hn : Change p u d j.val eT (deltaB f r j.val s))
    (hv : Change q v d j.val eT (deltaV f r j.val s)) :
    conv dot p q d j.val - conv dot u v d j.val = lngEnd f r j s := by
  rw [dot_split hd hn hv, add_comm]
  rfl

theorem determinant_split (hd : 2 ≤ d) {j : Fin d} {w z : Series (Vec K)}
    (hv : Change w z (d-1) j.val eT 0)
    (hx : Change p u (d-1) j.val (eX f s) (scale ((d:K)-j.val) (posVec r s j.val)))
    (hy : Change q v (d-1) j.val (eY f s) (scale ((j.val:K)+1) (posVec r s (j.val+1)))) :
    conv dot w (conv cross p q) (d-1) j.val -
    conv dot z (conv cross u v) (d-1) j.val = volEnd f r j s := by
  have h : 0 < d-1 := by omega
  rw [dot_split h hv (cross_split h hx hy)]
  simp [volEnd, dot, eT]

theorem exterior_split (hd : 2 ≤ d) {j : ℕ} {w z l m : Series (Vec K)}
    (hx : Change p u (d-1) j (eX f s) (scale ((d:K)-j) (posVec r s j)))
    (hy : Change q v (d-1) j (eY f s) (scale ((j:K)+1) (posVec r s (j+1))))
    (hbx : Change w z (d-1) j (f.BX s) (scale ((d:K)-j) (deltaB f r j s)))
    (hby : Change l m (d-1) j (f.BY s) (scale ((j:K)+1) (deltaB f r (j+1) s))) :
    (conv dot w q (d-1) j - conv dot l p (d-1) j) -
    (conv dot z v (d-1) j - conv dot m u (d-1) j) = rotEnd f r j s := by
  have h : 0 < d-1 := by omega
  rw [sub_sub_sub_comm, dot_split h hbx hy, dot_split h hby hx]
  unfold rotEnd
  ring

end QSR.Projection.Gauged
