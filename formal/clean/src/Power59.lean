import Band59
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3600000
set_option maxRecDepth 9000

variable {O : ValuationSubring K} {ε : K} {e : O} {m n b s t : ℕ} {x y : K}
namespace Band

theorem zero (O : ValuationSubring K) (ε : K) (e : O) (m n b : ℕ) :
    Band O ε e m n b 0 := by
  induction m generalizing n b with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    rw [Function.iterate_zero_apply,mul_zero]
    exact O.zero_mem
  | succ m ih =>
    refine make ?_ ?_
    · rw [mul_zero]; exact O.zero_mem
    · rw [map_zero]; exact ih _ _

theorem scalar (O : ValuationSubring K) (ε : K) (e : O) (m : ℕ)
    (lo : ConstantsIn O) (z : ℂ) : Band O ε e m 0 0 (algebraMap ℂ K z) := by
  have a : ε^0*(e:K)^0*algebraMap ℂ K z ∈ O := by
    rw [pow_zero,pow_zero,one_mul,one_mul]; exact lo z
  cases m with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    exact a
  | succ m =>
    apply make a
    rw [Derivation.map_algebraMap]
    exact zero _ _ _ _ _ _

theorem one (O : ValuationSubring K) (ε : K) (e : O) (m : ℕ) (lo : ConstantsIn O) :
    Band O ε e m 0 0 1 := by
  simpa only [map_one] using scalar O ε e m lo 1

theorem pow (a : Band O ε e m n b x) (lo : ConstantsIn O) (i : ℕ) :
    Band O ε e m (n*i) (b*i) (x^i) := by
  induction i with
  | zero => simpa only [pow_zero,Nat.mul_zero] using one O ε e m lo
  | succ i ih =>
    rw [Nat.mul_succ,Nat.mul_succ,pow_succ]
    exact ih.mul a

theorem inv (a : Band O ε e m 0 0 x) (ix : x⁻¹ ∈ O) :
    Band O ε e m 0 0 x⁻¹ := by
  have v : ε^0*(e:K)^0*x⁻¹ ∈ O := by simpa only [pow_zero,one_mul] using ix
  induction m with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    exact v
  | succ m ih =>
    apply make v
    rw [Derivation.leibniz_inv,smul_eq_mul,pow_two]
    have h := ih (a.cut (Nat.le_succ m))
    exact (h.mul h).neg.mul a.diff

theorem residue_zero (a : Band O ε e m n b x) (small : Reduces O ε 0) :
    Reduces O (ε^(n+1)*(e:K)^b*x) 0 := by
  let z : O := ⟨_,a.mem⟩
  have t := small.mul (Reduces.self z)
  rw [zero_mul] at t
  convert t using 1
  dsimp only [z]
  ring
end Band

end QSR.Integration.Ord.AxisField.Fast
