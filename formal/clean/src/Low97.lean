import Jets97
/-! Remainders after division by the actual squared position D.
The last step uses the lower bound from the P row at this same pole. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m₀ : Mark Ω B Ψ}
variable (h : Ready u m₀) (r : Remaining) {O : ValuationSubring K} {η : K}

def Light97 (O : ValuationSubring K) (η : K) (N : ℕ) (t : Term55) :=
  Reduces O (η^N * read55 h r t / disc94 h r) 0

theorem light_add97 {N : ℕ} {x y : Term55} (hx : Light97 h r O η N x)
    (hy : Light97 h r O η N y) : Light97 h r O η N (.add x y) := by
  unfold Light97 at hx hy
  have q := hx.add hy
  rw [zero_add,← add_div,← mul_add] at q
  exact q

theorem light_mul97 (N m n : ℕ) (wed : Bool) (x : Term55) (le : m+n ≤ N)
    (hx : Reduces O (η^(N-(m+n))*read55 h r x) 0)
    (hp : η^(m+n)*read55 h r (pair97 wed m n)/disc94 h r ∈ O) :
    Light97 h r O η N (.mul x (pair97 wed m n)) := by
  have q := hx.mul (Reduces.self (⟨_,hp⟩ : O))
  rw [zero_mul] at q
  change Reduces O ((η^(N-(m+n))*read55 h r x) *
    (η^(m+n)*read55 h r (pair97 wed m n)/disc94 h r)) 0 at q
  rw [← mul_div_assoc,mul_mul_mul_comm,← pow_add,Nat.sub_add_cancel le] at q
  exact q

theorem light_top97 (j : ℕ) (raw face rem : Term55) (sz : Size94 h r O η)
    (low : Reduces O ((k h)⁻¹^4 * η^j * read55 h r (.sub (.sub raw face) rem)) 0)
    (zero : read55 h r raw = 0) (lt : Light97 h r O η (j+1) rem) :
    Light97 h r O η (j+1) face := by
  have q := low.mul (Reduces.self (⟨_,sz.2.2.2⟩ : O))
  rw [zero_mul] at q
  change Reduces O ((k h)⁻¹^4 * η^j * ((read55 h r raw - read55 h r face) - read55 h r rem)
    * (η / ((k h)⁻¹^4 * disc94 h r))) 0 at q
  have nk : (k h)⁻¹^4 ≠ 0 := pow_ne_zero _ (inv_ne_zero (inc_ne (curvature_nonzero h)))
  rw [zero,← mul_div_assoc,mul_assoc ((k h)⁻¹^4),mul_assoc ((k h)⁻¹^4),
    mul_div_mul_left _ _ nk] at q
  unfold Light97 at lt ⊢
  convert (q.add lt).neg using 1
  · rw [pow_succ]
    ring
  · simp

end QSR.Integration.Ord.AxisField.Lower
