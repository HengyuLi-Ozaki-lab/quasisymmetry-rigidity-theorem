import Rat31

/-! Formal-jet weights on vector coefficients, convolution, and the
truncated position. The weights depend on the transverse degree. -/
noncomputable section
namespace QSR.Integration.Ord.JetWeight
open QSR.Projection QSR.Projection.Gauged Lead

structure RVec (a : ℕ) (v : Jet → Vec ℝ) : Prop where
  fst : Rat a (fun x => (v x).1)
  snd : Rat a (fun x => (v x).2.1)
  thd : Rat a (fun x => (v x).2.2)

def RSeries (a : ℕ → ℕ) (P : Jet → Series (Vec ℝ)) : Prop :=
  ∀ n i, RVec (a n) (fun x => P x n i)

theorem Rat.sum_range {a : ℕ} {f : Jet → ℕ → ℝ} (n : ℕ)
    (h : ∀ j < n, Rat a (fun x => f x j)) : Rat a (fun x => ∑ j ∈ Finset.range n, f x j) := by
  induction n with
  | zero => simp only [Finset.range_zero,Finset.sum_empty]; exact .fixed _
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact (ih (fun j hj => h j (by omega))).add (h n (by omega))

namespace RVec
variable {a b : ℕ} {v w : Jet → Vec ℝ}

theorem const (z : Vec ℝ) : RVec a (fun _ => z) :=
  ⟨.fixed _,.fixed _,.fixed _⟩

theorem up (x : RVec a v) (le : a ≤ b) : RVec b v :=
  ⟨x.fst.up le,x.snd.up le,x.thd.up le⟩

theorem add (x : RVec a v) (y : RVec a w) : RVec a (fun t => v t + w t) :=
  ⟨x.fst.add y.fst,x.snd.add y.snd,x.thd.add y.thd⟩

theorem sub (x : RVec a v) (y : RVec a w) : RVec a (fun t => v t - w t) :=
  ⟨x.fst.sub y.fst,x.snd.sub y.snd,x.thd.sub y.thd⟩

theorem times (c : ℝ) (x : RVec a v) : RVec a (fun t => scale c (v t)) :=
  ⟨(Rat.const c).left x.fst,(Rat.const c).left x.snd,(Rat.const c).left x.thd⟩

theorem inner (x : RVec a v) (y : RVec b w) : Rat (a+b) (fun t => dot (v t) (w t)) :=
  ((x.fst.mul y.fst).add (x.snd.mul y.snd)).add (x.thd.mul y.thd)

theorem outer (x : RVec a v) (y : RVec b w) : RVec (a+b) (fun t => cross (v t) (w t)) :=
  ⟨(x.snd.mul y.thd).sub (x.thd.mul y.snd),(x.thd.mul y.fst).sub (x.fst.mul y.thd),
    (x.fst.mul y.snd).sub (x.snd.mul y.fst)⟩

theorem sum_range {f : Jet → ℕ → Vec ℝ} (n : ℕ)
    (h : ∀ j < n, RVec a (fun t => f t j)) :
    RVec a (fun t => ∑ j ∈ Finset.range n, f t j) := by
  induction n with
  | zero => simp only [Finset.range_zero,Finset.sum_empty]; exact .const _
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact (ih (fun j hj => h j (by omega))).add (h n (by omega))

end RVec

namespace RSeries
variable {a b : ℕ → ℕ} {P Q : Jet → Series (Vec ℝ)}

theorem up (x : RSeries a P) (le : ∀ n, a n ≤ b n) : RSeries b P :=
  fun n i => (x n i).up (le n)

theorem scalar (u : Series ℝ) (x : RSeries a P) (mono : Monotone a) :
    RSeries a (fun t => conv scale u (P t)) := by
  intro n i
  unfold conv
  apply RVec.sum_range
  intro k _
  apply RVec.sum_range
  intro j _
  exact RVec.times _ ((x (n-k) (i-j)).up (mono (Nat.sub_le _ _)))

theorem inner (x : RSeries a P) (y : RSeries b Q) (n i w : ℕ)
    (le : ∀ d ≤ n, a d + b (n-d) ≤ w) : Rat w (fun t => conv dot (P t) (Q t) n i) := by
  unfold conv
  apply Rat.sum_range
  intro k hk
  apply Rat.sum_range
  intro j _
  exact ((x k j).inner (y (n-k) (i-j))).up (le k (by omega))

theorem outer (x : RSeries a P) (y : RSeries b Q) {c : ℕ → ℕ}
    (le : ∀ n, ∀ d ≤ n, a d + b (n-d) ≤ c n) :
    RSeries c (fun t => conv cross (P t) (Q t)) := by
  intro n i
  unfold conv
  apply RVec.sum_range
  intro k hk
  apply RVec.sum_range
  intro j _
  exact ((x k j).outer (y (n-k) (i-j))).up (le n k (by omega))

theorem trunc (l : ℕ) (x : RSeries a P) : RSeries a (fun t => restrict l (P t)) := by
  intro n j
  simp only [restrict]
  split_ifs
  · exact x n j
  · exact RVec.const _

theorem shift (x : RSeries a P) : RSeries (fun n => a (n+1)) (fun t => dX (P t)) ∧
    RSeries (fun n => a (n+1)) (fun t => dY (P t)) ∧ RSeries a (fun t => radial (P t)) :=
  ⟨fun n i => RVec.times _ (x (n+1) i),fun n i => RVec.times _ (x (n+1) (i+1)),
    fun n i => RVec.times _ (x n i)⟩

theorem angular (p : Params ℝ Jet) (x : RSeries a P) :
    RSeries a (fun t => jterm p (P t)) := by
  intro n i
  simp only [jterm]
  split_ifs
  · exact (RVec.times (p.b * (i+1)) (x n (i+1))).sub (.const 0)
  · exact (RVec.times (p.b * (i+1)) (x n (i+1))).sub
      (RVec.times (p.a * (↑n+1-i)) (x n (i-1)))

end RSeries

theorem rat_atY {n a : ℕ} {p : Fin n → Jet → ℝ}
    (g : ∀ i, Rat a (p i)) (i : ℕ) : Rat a (atY p i) := by
  unfold atY
  split
  · exact g _
  · exact Rat.fixed 0

theorem rat_empty {a : ℕ} (n i : ℕ) :
    RVec a (fun t => posVec (emptyPos n : Position ℝ Jet n) t i) := by
  cases i <;> simp only [posVec,emptyPos,vCoeff,atY] <;> split_ifs <;> exact RVec.const 0

noncomputable def posWt (n : ℕ) : ℕ := min (n-1) 1

theorem rat_pos {c : Coeff} {r : Remaining} {z : Pair} {p : Position ℝ Jet 2}
    (s : ∀ i, RVec 1 (fun t => posVec p t i)) :
    RSeries posWt (pos (config c r z) p (emptyPos 3)) := by
  intro n i
  match n with
  | 0 => exact RVec.const _
  | 1 =>
    match i with
    | 0 => exact ⟨Rat.const _,(Rat.const 1).div Rat.k (fun _ h => h),Rat.k.mul Rat.j⟩
    | 1 => exact ⟨Rat.const _,Rat.const _,Rat.k⟩
    | _+2 => exact RVec.const _
  | 2 => exact s i
  | 3 => exact rat_empty 3 i
  | _+4 => exact RVec.const _

end QSR.Integration.Ord.JetWeight
