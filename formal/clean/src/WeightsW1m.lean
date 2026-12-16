import JointCases149
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {O : ValuationSubring K} {x y z l a b : K} {n : ℕ}

/-- Finite sums of monomials of weight at least n with coefficients in O. -/
inductive OrderW1m (O : ValuationSubring K) (x y z : K) (n : ℕ) : K → Prop
  | term (i j k : ℕ) (c : K) (mc : c ∈ O) (wt : n ≤ i+j+4*k) :
      OrderW1m O x y z n (x^i*y^j*z^k*c)
  | add {a b : K} (s : OrderW1m O x y z n a) (t : OrderW1m O x y z n b) :
      OrderW1m O x y z n (a+b)

theorem smallSumW1m (u : Reduces O (a/l) 0) (v : Reduces O (b/l) 0) :
    Reduces O ((a+b)/l) 0 := by
  rw [add_div]
  simpa only [add_zero] using u.add v

theorem divideW1m (sl : Reduces O l 0) (nl : l≠0)
    (hx : x/l∈O) (hy : y/l∈O) (hz : z/l^4∈O) (s : OrderW1m O x y z (n+1) a) :
    Reduces O (a/l^n) 0 := by
  induction s with
  | add _ _ h₁ h₂ => exact smallSumW1m h₁ h₂
  | term i j k c mc wt =>
    have e : x^i*y^j*z^k*c/l^n =
        l^(i+j+4*k-n)*((x/l)^i*(y/l)^j*(z/l^4)^k*c) := by
      rw [div_pow,div_pow,div_pow,div_mul_div_comm,div_mul_div_comm,←pow_add,←pow_mul,
        ←pow_add,div_mul_eq_mul_div,←mul_div_assoc]
      have h := pow_ne_zero (i+j+4*k-n) nl
      rw [show l^(i+j+4*k) = l^(i+j+4*k-n)*l^n by
        rw [←pow_add,Nat.sub_add_cancel (by omega)]]
      rw [mul_div_mul_left _ _ h]
    have mi := O.toSubring.mul_mem (O.toSubring.mul_mem
      (O.toSubring.mul_mem (O.pow_mem hx i) (O.pow_mem hy j)) (O.pow_mem hz k)) mc
    have sm := sl.pow (i+j+4*k-n)
    rw [zero_pow (by omega : i+j+4*k-n≠0)] at sm
    have r := smulW1f sm mi
    rw [e]
    exact r

end QSR.Integration.Ord.AxisField.Lower
