import Assembly58
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3600000
set_option maxRecDepth 9000

/-! Bounds on derivatives in the actual field. Neither ε nor e is
differentiated. They are reinserted only after taking each derivative. -/
def Band (O : ValuationSubring K) (ε : K) (e : O) (m n b : ℕ) (x : K) : Prop :=
  ∀ i : ℕ, i ≤ m → ε^(n+i)*(e:K)^(b+i)*δ^[i] x ∈ O

variable {O : ValuationSubring K} {ε : K} {e : O} {m n b s t : ℕ} {x y : K}
namespace Band

theorem mem (a : Band O ε e m n b x) : ε^n*(e:K)^b*x ∈ O :=
  a 0 (Nat.zero_le _)

theorem cut (a : Band O ε e m n b x) (h : s ≤ m) :
    Band O ε e s n b x := fun i hi => a i (hi.trans h)

theorem diff (a : Band O ε e (m+1) n b x) :
    Band O ε e m (n+1) (b+1) (δ x) := by
  intro i hi
  simpa only [Function.iterate_succ_apply, Nat.add_assoc,Nat.add_comm 1 i]
    using a (i+1) (Nat.succ_le_succ hi)

theorem make (a : ε^n*(e:K)^b*x ∈ O) (d : Band O ε e m (n+1) (b+1) (δ x)) :
    Band O ε e (m+1) n b x := by
  rintro (_|i) hi
  · exact a
  · simpa only [Function.iterate_succ_apply, Nat.add_assoc,Nat.add_comm 1 i]
      using d i (Nat.le_of_succ_le_succ hi)

theorem raise (a : Band O ε e m n b x) (h : ε ∈ O) (f : n ≤ s) (g : b ≤ t) :
    Band O ε e m s t x := by
  intro i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le f
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le g
  convert O.toSubring.mul_mem (O.toSubring.mul_mem (O.pow_mem h j) (O.pow_mem e.property k))
    (a i hi) using 1
  simp only [pow_add]
  ring

theorem add (a : Band O ε e m n b x) (c : Band O ε e m n b y) :
    Band O ε e m n b (x+y) := by
  induction m generalizing x y n b with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    change ε^n*(e:K)^b*(x+y) ∈ O
    rw [mul_add]
    exact O.toSubring.add_mem a.mem c.mem
  | succ m ih =>
    apply make
    · rw [mul_add]; exact O.toSubring.add_mem a.mem c.mem
    · rw [map_add]; exact ih a.diff c.diff

theorem neg (a : Band O ε e m n b x) : Band O ε e m n b (-x) := by
  induction m generalizing x n b with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    change ε^n*(e:K)^b*(-x) ∈ O
    rw [mul_neg]
    exact O.toSubring.neg_mem a.mem
  | succ m ih =>
    apply make
    · rw [mul_neg]; exact O.toSubring.neg_mem a.mem
    · rw [map_neg]; exact ih a.diff

theorem sub (a : Band O ε e m n b x) (c : Band O ε e m n b y) :
    Band O ε e m n b (x-y) := by
  rw [sub_eq_add_neg]
  exact a.add c.neg

theorem mul (a : Band O ε e m n b x) (c : Band O ε e m s t y) :
    Band O ε e m (n+s) (b+t) (x*y) := by
  have v : ε^(n+s)*(e:K)^(b+t)*(x*y) ∈ O := by
    convert O.toSubring.mul_mem a.mem c.mem using 1
    rw [pow_add,pow_add]; ring
  induction m generalizing x y n b s t with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    exact v
  | succ m ih =>
    apply make v
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    have ih' {q w i j : ℕ} {u z : K} (p : Band O ε e m q w u) (r : Band O ε e m i j z) :
        Band O ε e m (q+i) (w+j) (u*z) := by
      apply ih p r
      convert O.toSubring.mul_mem p.mem r.mem using 1
      rw [pow_add,pow_add]; ring
    apply Band.add
    · simpa only [Nat.add_assoc] using ih' (a.cut (Nat.le_succ m)) c.diff
    · simpa only [← Nat.add_assoc,Nat.add_comm s n,Nat.add_comm t b]
        using ih' (c.cut (Nat.le_succ m)) a.diff

end Band

end QSR.Integration.Ord.AxisField.Fast
