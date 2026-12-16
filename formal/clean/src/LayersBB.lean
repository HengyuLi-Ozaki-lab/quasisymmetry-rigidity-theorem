import TruncBB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000

namespace CutBB
variable {O : ValuationSubring K} {σ : ℕ → K} {ρ C : K} {n j i a b : ℕ}
variable {x y : K} {p q : Raw}

noncomputable def layer (n : ℕ) (p q : Raw) (j : ℕ) :=
  (shell j p).fast (head (n-j) q)

noncomputable def telescope (n : ℕ) (p q : Raw) : ℕ → Raw :=
  Nat.rec (layer n p q 0) (fun j t => t.plus (layer n p q (j+1)))

noncomputable def product (n : ℕ) (p q : Raw) := telescope n p q n

theorem At.times (c : At O σ ρ) (lt : j ≤ n) (u : x/ρ^j∈O)
    (v : Tiny134 O (ρ^(n-j)) y) : Tiny134 O (ρ^n) (x*y) := by
  have t := v.mul u
  unfold Tiny134 at t
  rw [div_mul_eq_mul_div,div_div,←pow_add,Nat.add_sub_of_le lt] at t
  exact t

theorem At.layer (c : At O σ ρ) (hp : p.cap a) (hq : q.cap b) (s : a+b<65536)
    (le : j ≤ n) :
    Tiny134 O (ρ^n) ((shell j p).meaning σ*q.meaning σ-(CutBB.layer n p q j).meaning σ) ∧
      (CutBB.layer n p q j).cap (a+b) := by
  obtain ⟨eq,h⟩ := Raw.fast_spec σ (cap_shell j hp) (cap_head (n-j) hq) s
  refine ⟨?_,h⟩
  rw [CutBB.layer,eq,←mul_sub]
  exact c.times le (c.equal j p) (c.upper (n-j) q)

theorem At.telescoped (c : At O σ ρ) (hp : p.cap a) (hq : q.cap b) (s : a+b<65536)
    (le : j ≤ n) :
    Tiny134 O (ρ^n) ((head j p).meaning σ*q.meaning σ-(telescope n p q j).meaning σ) ∧
      (telescope n p q j).cap (a+b) := by
  induction j with
  | zero =>
    rw [head_zero]
    exact c.layer hp hq s le
  | succ j ih =>
    obtain ⟨t,e⟩ := ih (Nat.le_of_succ_le le)
    obtain ⟨u,f⟩ := c.layer hp hq s le
    refine ⟨?_,Raw.plus_cap e f⟩
    change Tiny134 O (ρ^n) ((head (j+1) p).meaning σ*q.meaning σ-
      ((telescope n p q j).plus (CutBB.layer n p q (j+1))).meaning σ)
    rw [head_succ,Raw.plus_spec,add_mul,add_sub_add_comm]
    exact t.add u

theorem At.truncated (c : At O σ ρ) (n : ℕ)
    (hp : p.cap a) (hq : q.cap b) (s : a+b<65536) :
    Tiny134 O (ρ^n) (p.meaning σ*q.meaning σ-(product n p q).meaning σ) ∧
      (product n p q).cap (a+b) := by
  obtain ⟨t,e⟩ := c.telescoped hp hq s (le_refl n)
  have i := c.equal 0 q
  rw [pow_zero,div_one,←head_zero] at i
  have j := c.upper 0 q
  unfold Tiny134 at j
  rw [pow_zero,div_one] at j
  have q0 := O.toSubring.add_mem (as_member j) i
  rw [sub_add_cancel] at q0
  have v := ((c.upper n p).mul q0)
  rw [mul_comm,sub_mul] at v
  have w := v.add t
  rw [sub_add_sub_cancel] at w
  exact ⟨w,e⟩

end CutBB

end QSR.Integration.Ord.AxisField.Lower.OriginAS
