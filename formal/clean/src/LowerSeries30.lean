import Terms30

/-! Weighted coefficient bounds for vector-valued bivariate series. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third.LowerWeight
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {f : Fiber δ (k h) (j h)}

def VecW (f : Fiber δ (k h) (j h)) (n : ℕ) (x : Vec K) : Prop :=
  f.W n x.1 ∧ f.W n x.2.1 ∧ f.W n x.2.2

def Tab (f : Fiber δ (k h) (j h)) (a : ℕ → ℕ) (p : Series (Vec K)) : Prop :=
  ∀ n i, VecW f (a n) (p n i)

namespace VecW
variable {a b : ℕ} {x y : Vec K}

theorem zero : VecW f a 0 :=
  ⟨.of_mem (zero_mem _),.of_mem (zero_mem _),.of_mem (zero_mem _)⟩

theorem up (p : VecW f a x) (le : a ≤ b) : VecW f b x :=
  ⟨p.1.up le,p.2.1.up le,p.2.2.up le⟩

theorem add (p : VecW f a x) (q : VecW f a y) : VecW f a (x + y) :=
  ⟨p.1.add q.1,p.2.1.add q.2.1,p.2.2.add q.2.2⟩

theorem sub (p : VecW f a x) (q : VecW f a y) : VecW f a (x - y) :=
  ⟨p.1.sub q.1,p.2.1.sub q.2.1,p.2.2.sub q.2.2⟩

theorem by_scalar (p : VecW f a x) {c : K} (mem : c ∈ L h 1) : VecW f a (scale c x) :=
  ⟨.left mem p.1,.left mem p.2.1,.left mem p.2.2⟩

theorem inner (p : VecW f a x) (q : VecW f b y) : f.W (a+b) (dot x y) :=
  ((p.1.mul q.1).add (p.2.1.mul q.2.1)).add (p.2.2.mul q.2.2)

theorem wedge (p : VecW f a x) (q : VecW f b y) : VecW f (a+b) (cross x y) :=
  ⟨(p.2.1.mul q.2.2).sub (p.2.2.mul q.2.1),
   (p.2.2.mul q.1).sub (p.1.mul q.2.2),
   (p.1.mul q.2.1).sub (p.2.1.mul q.1)⟩

theorem sum (s : Finset ℕ) {P : ℕ → Vec K} (p : ∀ i ∈ s, VecW f a (P i)) :
    VecW f a (∑ i ∈ s, P i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (p i (Finset.mem_insert_self _ _)).add (ih (fun j hj => p j (Finset.mem_insert_of_mem hj)))

theorem scalar_sum (s : Finset ℕ) {P : ℕ → K} (p : ∀ i ∈ s, f.W a (P i)) :
    f.W a (∑ i ∈ s, P i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .of_mem (zero_mem _)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (p i (Finset.mem_insert_self _ _)).add (ih (fun j hj => p j (Finset.mem_insert_of_mem hj)))

end VecW

namespace Tab
variable {a b : ℕ → ℕ} {p q : Series (Vec K)}

theorem lift (hp : Tab f a p) (le : ∀ n, a n ≤ b n) : Tab f b p :=
  fun n i => (hp n i).up (le n)

theorem add (hp : Tab f a p) (hq : Tab f a q) : Tab f a (p+q) :=
  fun n i => (hp n i).add (hq n i)

theorem cut (hp : Tab f a p) (d : ℕ) : Tab f a (restrict d p) := by
  intro n i
  unfold restrict
  split
  · exact hp n i
  · exact VecW.zero

theorem dx (hp : Tab f a p) : Tab f (fun n => a (n+1)) (dX p) :=
  fun n i => (hp (n+1) i).by_scalar
    (sub_mem (add_mem ((L h 1).natCast_mem n) (one_mem _)) ((L h 1).natCast_mem i))

theorem dy (hp : Tab f a p) : Tab f (fun n => a (n+1)) (dY p) :=
  fun n i => (hp (n+1) (i+1)).by_scalar (add_mem ((L h 1).natCast_mem i) (one_mem _))

theorem rad (hp : Tab f a p) : Tab f a (radial p) :=
  fun n i => (hp n i).by_scalar ((L h 1).natCast_mem n)

theorem spin (hp : Tab f a p) {r : Remaining} (cf : Coeff h r) :
    Tab f a (jterm (domainParams h r) p) := by
  intro n i
  unfold jterm
  apply VecW.sub
  · exact (hp n (i+1)).by_scalar (mul_mem cf.b (add_mem ((L h 1).natCast_mem i) (one_mem _)))
  split
  · exact VecW.zero
  · exact (hp n (i-1)).by_scalar (mul_mem cf.a
      (sub_mem (add_mem ((L h 1).natCast_mem n) (one_mem _)) ((L h 1).natCast_mem i)))

theorem scalar (hp : Tab f a p) (mono : Monotone a) {x : Series K}
    (hx : ∀ n i, x n i ∈ L h 1) : Tab f a (conv scale x p) := by
  intro n i
  unfold conv
  apply VecW.sum
  intro d _
  apply VecW.sum
  intro j _
  exact ((hp (n-d) (i-j)).up (mono (Nat.sub_le _ _))).by_scalar (hx d j)

theorem inner (hp : Tab f a p) (hq : Tab f b q) (n i w : ℕ)
    (le : ∀ d ≤ n, a d + b (n-d) ≤ w) : f.W w (conv dot p q n i) := by
  unfold conv
  apply VecW.scalar_sum
  intro d hd
  apply VecW.scalar_sum
  intro j _
  exact ((hp d j).inner (hq (n-d) (i-j))).up (le d (Nat.le_of_lt_succ (Finset.mem_range.mp hd)))

theorem wedge (hp : Tab f a p) (hq : Tab f b q) {c : ℕ → ℕ}
    (le : ∀ n, ∀ d ≤ n, a d + b (n-d) ≤ c n) : Tab f c (conv cross p q) := by
  intro n i
  unfold conv
  apply VecW.sum
  intro d hd
  apply VecW.sum
  intro j _
  exact ((hp d j).wedge (hq (n-d) (i-j))).up (le n d (Nat.le_of_lt_succ (Finset.mem_range.mp hd)))

end Tab
end QSR.Integration.Ord.AxisField.Third.LowerWeight
