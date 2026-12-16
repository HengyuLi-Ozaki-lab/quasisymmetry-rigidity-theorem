import Terms101
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


def Thin101 (O : ValuationSubring K) (η : K) (N : ℕ) (t : Term55) :=
  Reduces O ((k h)⁻¹^2 * η^N * read55 h r t / disc94 h r) 0

theorem thin_add101 {N : ℕ} {x y : Term55} (hx : Thin101 h r O η N x)
    (hy : Thin101 h r O η N y) : Thin101 h r O η N (.add x y) := by
  unfold Thin101 at hx hy
  have q := hx.add hy
  rw [zero_add,← add_div,← mul_add] at q
  exact q

theorem thin_mul101 (N p n : ℕ) (wed : Bool) (x : Term55) (le : p+n ≤ N)
    (hx : Reduces O ((k h)⁻¹^2*η^(N-(p+n))*read55 h r x) 0)
    (hp : η^(p+n)*read55 h r (pair97 wed p n)/disc94 h r ∈ O) :
    Thin101 h r O η N (.mul x (pair97 wed p n)) := by
  have q := hx.mul (Reduces.self (⟨_,hp⟩ : O))
  rw [zero_mul] at q
  change Reduces O (((k h)⁻¹^2*η^(N-(p+n))*read55 h r x) *
    (η^(p+n)*read55 h r (pair97 wed p n)/disc94 h r)) 0 at q
  rw [← mul_div_assoc,mul_mul_mul_comm,mul_assoc ((k h)⁻¹^2),← pow_add,Nat.sub_add_cancel le] at q
  exact q

theorem thin_top101 (j : ℕ) (raw face rem : Term55) (sz : Size94 h r O η)
    (low : Reduces O ((k h)⁻¹^6 * η^j * read55 h r (.sub (.sub raw face) rem)) 0)
    (zero : read55 h r raw = 0) (lt : Thin101 h r O η (j+1) rem) :
    Thin101 h r O η (j+1) face := by
  have q := low.mul (Reduces.self (⟨_,sz.2.2.2⟩ : O))
  rw [zero_mul] at q
  change Reduces O ((k h)⁻¹^6 * η^j * ((read55 h r raw - read55 h r face) - read55 h r rem)
    * (η / ((k h)⁻¹^4 * disc94 h r))) 0 at q
  have nk : (k h)⁻¹^4 ≠ 0 := pow_ne_zero _ (inv_ne_zero (inc_ne (curvature_nonzero h)))
  rw [zero,← mul_div_assoc,show (k h)⁻¹^6 = (k h)⁻¹^4*(k h)⁻¹^2 from pow_add _ 4 2,
    mul_assoc ((k h)⁻¹^4),mul_assoc ((k h)⁻¹^4),mul_assoc ((k h)⁻¹^4),
    mul_div_mul_left _ _ nk] at q
  unfold Thin101 at lt ⊢
  convert (q.add lt).neg using 1
  · rw [pow_succ]
    ring
  · simp

theorem thin_read101 {N : ℕ} {face diff : Term55} {v : ResidueField O}
    (lt : Thin101 h r O η N (.add face diff))
    (sd : Reduces O ((k h)⁻¹^2*η^N*read55 h r diff/disc94 h r) (-v)) :
    Reduces O ((k h)⁻¹^2*η^N*read55 h r face/disc94 h r) v := by
  change Reduces O ((k h)⁻¹^2*η^N*(read55 h r face+read55 h r diff)/disc94 h r) 0 at lt
  rw [mul_add,add_div] at lt
  have e := lt.sub sd
  rw [add_sub_cancel_right,zero_sub,neg_neg] at e
  exact e

end QSR.Integration.Ord.AxisField.Lower

