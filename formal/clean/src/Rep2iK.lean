import Sparse2iK
noncomputable section
namespace QSR.Integration.RankI
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2200000000
set_option maxRecDepth 300000

variable {F : Type} [Field F] {p t m h : F}

structure Ops (p : F) : Prop where
  add : ∀ {b d : ℕ} {n r : ℤ} {x y : F}, Lift p b n x → Lift p d r y → Lift p (b+d) (n+r) (x+y)
  mul : ∀ {b d : ℕ} {n r : ℤ} {x y : F}, Lift p b n x → Lift p d r y → Lift p (b*d) (n*r) (x*y)
  lit : ∀ n : ℤ, Lift p n.natAbs n (n:F)
  indet : Lift p 1 radix p
  cancel : ∀ {b : ℕ} {n : ℤ} {x : F}, Lift p b n x → b < (2:ℕ)^384 → n=0 → x=0

inductive Rep (p t m h : F) : Row → F → Prop
  | nil : Rep p t m h .nil 0
  | node {i j k b : ℕ} {n : ℤ} {x y : F} {s : Row} :
      Lift p b n x → Rep p t m h s y →
      Rep p t m h (.node i j k b n s) (x*m^i*h^j*t^k+y)

namespace Rep
variable {u v : Row} {x y : F}

theorem plus (ops : Ops p) (a : Rep p t m h u x) (c : Rep p t m h v y) :
    Rep p t m h (u.plus v) (x+y) := by
  induction a generalizing v y with
  | nil => rw [zero_add];exact c
  | @node i j k b n x z s l r ih =>
    induction c with
    | nil => rw [add_zero];exact .node l r
    | @node i' j' k' b' n' x' z' s' l' r' ih' =>
      change Rep _ _ _ _
        (if i=i' ∧ j=j' ∧ k=k' then .node i j k (b+b') (n+n') (s.plus s')
         else if Row.key i j k < Row.key i' j' k' then
           .node i j k b n (s.plus (.node i' j' k' b' n' s'))
         else .node i' j' k' b' n' ((Row.node i j k b n s).plus s')) _
      split
      · next eq =>
          obtain ⟨rfl,rfl,rfl⟩ := eq
          convert Rep.node (i:=i) (j:=j) (k:=k) (ops.add l l') (ih r') using 1
          ring
      split
      · rw [add_assoc];exact .node l (ih (.node l' r'))
      · rw [add_left_comm];exact .node l' ih'

theorem shift (ops : Ops p) (i j k : ℕ) {b : ℕ} {n : ℤ}
    (a : Lift p b n x) (c : Rep p t m h v y) :
    Rep p t m h (Row.shift i j k b n v) (x*m^i*h^j*t^k*y) := by
  induction c with
  | nil => rw [mul_zero];exact .nil
  | @node i' j' k' b' n' x' z' s' l r ih =>
    change Rep _ _ _ _ (.node (i+i') (j+j') (k+k') (b*b') (n*n') (Row.shift i j k b n s')) _
    convert Rep.node (i:=i+i') (j:=j+j') (k:=k+k') (ops.mul a l) ih using 1
    simp only [pow_add]
    ring

theorem mul (ops : Ops p) (a : Rep p t m h u x) (c : Rep p t m h v y) :
    Rep p t m h (u.mul v) (x*y) := by
  induction a with
  | nil => rw [zero_mul];exact .nil
  | @node i j k b n x z s l r ih =>
    rw [add_mul]
    exact plus ops (shift ops i j k l c) ih

theorem cancel (ops : Ops p) (a : Rep p t m h u x) (e : u.zero = true) : x=0 := by
  induction a with
  | nil => rfl
  | @node i j k b n x z s l r ih =>
    change ((n==0) && decide (b<2^384) && s.zero) = true at e
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
    rw [ops.cancel l e.1.2 e.1.1,ih e.2]
    ring

end Rep

end QSR.Integration.RankI

