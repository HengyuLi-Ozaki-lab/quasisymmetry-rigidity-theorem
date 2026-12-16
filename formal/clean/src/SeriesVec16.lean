import Rat16

/-! Rationality of vector coefficients and finite transverse convolutions.
All index restrictions are independent of the jet. -/
noncomputable section
namespace QSR.Integration.Ord.JetRat
open QSR.Projection QSR.Projection.Gauged Lead

structure RVec (v : Jet → Vec ℝ) : Prop where
  fst : Rat (fun x => (v x).1)
  snd : Rat (fun x => (v x).2.1)
  thd : Rat (fun x => (v x).2.2)

def RSeries (P : Jet → Series (Vec ℝ)) : Prop :=
  ∀ n i, RVec (fun x => P x n i)

theorem Rat.sum_range {f : Jet → ℕ → ℝ} (n : ℕ)
    (h : ∀ j, Rat (fun x => f x j)) : Rat (fun x => ∑ j ∈ Finset.range n, f x j) := by
  induction n with
  | zero => simp only [Finset.range_zero,Finset.sum_empty]; exact .const _
  | succ n ih => simp only [Finset.sum_range_succ]; exact ih.add (h n)

namespace RVec
variable {v w : Jet → Vec ℝ}

theorem const (z : Vec ℝ) : RVec (fun _ => z) :=
  ⟨.const _,.const _,.const _⟩

theorem add (a : RVec v) (b : RVec w) : RVec (fun x => v x + w x) :=
  ⟨a.fst.add b.fst,a.snd.add b.snd,a.thd.add b.thd⟩

theorem sub (a : RVec v) (b : RVec w) : RVec (fun x => v x - w x) :=
  ⟨a.fst.sub b.fst,a.snd.sub b.snd,a.thd.sub b.thd⟩

theorem times (c : ℝ) (a : RVec v) : RVec (fun x => scale c (v x)) :=
  ⟨(Rat.const c).mul a.fst,(Rat.const c).mul a.snd,(Rat.const c).mul a.thd⟩

theorem inner (a : RVec v) (b : RVec w) : Rat (fun x => dot (v x) (w x)) :=
  ((a.fst.mul b.fst).add (a.snd.mul b.snd)).add (a.thd.mul b.thd)

theorem outer (a : RVec v) (b : RVec w) : RVec (fun x => cross (v x) (w x)) :=
  ⟨(a.snd.mul b.thd).sub (a.thd.mul b.snd),(a.thd.mul b.fst).sub (a.fst.mul b.thd),
    (a.fst.mul b.snd).sub (a.snd.mul b.fst)⟩

theorem sum_range {f : Jet → ℕ → Vec ℝ} (n : ℕ)
    (h : ∀ j, RVec (fun x => f x j)) : RVec (fun x => ∑ j ∈ Finset.range n, f x j) := by
  induction n with
  | zero => simp only [Finset.range_zero,Finset.sum_empty]; exact .const _
  | succ n ih => simp only [Finset.sum_range_succ]; exact ih.add (h n)

end RVec

namespace RSeries
variable {P Q : Jet → Series (Vec ℝ)}

theorem scalar (u : Series ℝ) (a : RSeries P) :
    RSeries (fun x => conv scale u (P x)) := by
  intro n i
  unfold conv
  apply RVec.sum_range
  intro k
  apply RVec.sum_range
  intro j
  exact RVec.times _ (a (n-k) (i-j))

theorem inner (a : RSeries P) (b : RSeries Q) :
    ∀ n i, Rat (fun x => conv dot (P x) (Q x) n i) := by
  intro n i
  unfold conv
  apply Rat.sum_range
  intro k
  apply Rat.sum_range
  intro j
  exact (a k j).inner (b (n-k) (i-j))

theorem outer (a : RSeries P) (b : RSeries Q) :
    RSeries (fun x => conv cross (P x) (Q x)) := by
  intro n i
  unfold conv
  apply RVec.sum_range
  intro k
  apply RVec.sum_range
  intro j
  exact (a k j).outer (b (n-k) (i-j))

theorem trunc (l : ℕ) (a : RSeries P) : RSeries (fun x => restrict l (P x)) := by
  intro n j
  simp only [restrict]
  split_ifs
  · exact a n j
  · exact RVec.const _

theorem shift (a : RSeries P) : RSeries (fun x => dX (P x)) ∧
    RSeries (fun x => dY (P x)) ∧ RSeries (fun x => radial (P x)) :=
  ⟨fun n i => RVec.times _ (a (n+1) i),fun n i => RVec.times _ (a (n+1) (i+1)),
    fun n i => RVec.times _ (a n i)⟩

theorem angular (p : Params ℝ Jet) (a : RSeries P) :
    RSeries (fun x => jterm p (P x)) := by
  intro n i
  simp only [jterm]
  split_ifs
  · exact (RVec.times (p.b * (i+1)) (a n (i+1))).sub (.const 0)
  · exact (RVec.times (p.b * (i+1)) (a n (i+1))).sub
      (RVec.times (p.a * (↑n+1-i)) (a n (i-1)))

end RSeries

theorem rat_atY {n : ℕ} {p : Fin n → Jet → ℝ}
    (g : ∀ i, Rat (p i)) (i : ℕ) : Rat (atY p i) := by
  unfold atY
  split
  · exact g _
  · exact Rat.const 0

theorem rat_empty (n i : ℕ) :
    RVec (fun t => posVec (emptyPos n : Position ℝ Jet n) t i) := by
  cases i <;> simp only [posVec,emptyPos,vCoeff,atY] <;> split_ifs <;> exact RVec.const 0

theorem rat_pos {c : Coeff} {r : Remaining} {z : Pair} {p : Position ℝ Jet 2}
    (s : ∀ i, RVec (fun t => posVec p t i)) :
    RSeries (pos (config c r z) p (emptyPos 3)) := by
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

end QSR.Integration.Ord.JetRat
