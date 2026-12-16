import Cut2o
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f

namespace PackT
variable {O : ValuationSubring K} {e : K} {σ : ℕ → K}

structure Scaled2o (O : ValuationSubring K) (e : K) (σ : ℕ → K) : Prop where
  co : ConstantsIn O
  integral : e∈O
  units : (e*basis σ)⁻¹∈O
  nz : e*basis σ ≠ 0
  bounds : ∀ i : ℕ, i < 62 → e ^ price2o i * σ i ∈ O

theorem Scaled2o.term (h : Scaled2o O e σ) (n : ℕ) :
    e ^ score2o n * value σ n ∈ O := by
  have t (j : ℕ) (hj : j ≤ 62) :
      e ^ tally2o n j * (∏ i ∈ Finset.range j, σ i ^ digit n i) ∈ O := by
    induction j with
    | zero =>
      rw [Finset.range_zero,Finset.prod_empty]
      change e ^ (0:ℕ) * 1 ∈ O
      rw [pow_zero,mul_one]
      exact O.one_mem
    | succ j ih =>
      rw [Finset.prod_range_succ]
      change e ^ (tally2o n j + price2o j * digit n j) * _ ∈ O
      have u := O.pow_mem (h.bounds j hj) (digit n j)
      rw [mul_pow,← pow_mul] at u
      rw [pow_add,mul_mul_mul_comm]
      exact O.mul_mem _ _ (ih (Nat.le_of_succ_le hj)) u
  exact t 62 le_rfl

theorem Scaled2o.node (h : Scaled2o O e σ) (n m : ℕ) (u : ℤ) (le : score2o n ≤ m) :
    e^m * ((u:K)*value σ n) ∈ O := by
  have c : (u:K)∈O := intCast_mem O.toSubring u
  have p := O.toSubring.mul_mem (O.pow_mem h.integral (m-score2o n)) (O.toSubring.mul_mem c (h.term n))
  rw [mul_left_comm (u:K),←mul_assoc,← pow_add,Nat.sub_add_cancel le] at p
  exact p

theorem Scaled2o.raw (h : Scaled2o O e σ) (p : Raw) (n : ℕ) (le : p.height2o ≤ n) :
    e^n*p.meaning σ ∈ O := by
  induction p with
  | nil =>
    change e^n*(0:K) ∈ O
    rw [mul_zero]
    exact O.zero_mem
  | node i u p ih =>
    change max (score2o i) p.height2o ≤ n at le
    rw [Raw.mn,mul_add]
    exact O.toSubring.add_mem (h.node i n u (le_of_max_le_left le)) (ih (le_of_max_le_right le))

theorem Scaled2o.cut (h : Scaled2o O e σ) (p : Raw) (n : ℕ) :
    e^n*(p.meaning σ - (p.high2o n).meaning σ) ∈ O := by
  induction p with
  | nil =>
    change e^n*((0:K)-0) ∈ O
    rw [sub_self,mul_zero]
    exact O.zero_mem
  | node i u p ih =>
    change e^n*(Raw.meaning σ (.node i u p) -
      Raw.meaning σ (if n < score2o i then .node i u (p.high2o n) else p.high2o n)) ∈ O
    rw [Raw.mn]
    split
    · rw [Raw.mn,add_sub_add_left_eq_sub]
      exact ih
    · next hle =>
      rw [add_sub_assoc,mul_add]
      exact O.toSubring.add_mem (h.node i n u (le_of_not_gt hle)) ih

theorem Raw.high_cap2o {p : Raw} {b : ℕ} (c : p.cap b) (n : ℕ) : (p.high2o n).cap b := by
  induction p with
  | nil => trivial
  | node i u p ih =>
    change Raw.cap b (if n < score2o i then .node i u (p.high2o n) else p.high2o n)
    split
    · exact ⟨c.1,ih c.2⟩
    · exact ih c.2

end PackT

end QSR.Integration.Ord.AxisField.Lower
