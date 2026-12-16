import Limit75
/-! When η/t² is a unit, the strict two-weight estimate also gives a
pure η-power estimate on the very same physical term. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem low76 (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
    {η : K} {w v b : ResidueField O} (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (g : Tangent69 h O η) (hb : Reduces O (η / (k h)⁻¹^2) b) (nb : b ≠ 0)
    (i : ℕ) (t : Term55) (cert : check70 (2*i) 6 6 (runCode t) = true) :
    Reduces O (η^i * read55 h r t) 0 := by
  have lt := as_member (hb.inv nb)
  rw [inv_div] at lt
  have le : η/η ∈ O := by rw [div_self g.ne]; exact O.one_mem
  have slots := slots70 h r co st g (as_member hw) (as_member hu)
  have q := low70 h r co st g.tiny g.ne lt le slots (2*i) 6 6 t cert
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ g.ne),pow_mul] at q
  have nk : (k h)⁻¹ ≠ 0 := inv_ne_zero (inc_ne (curvature_nonzero h))
  have z := (hb.pow i).mul q
  rwa [mul_zero,← mul_assoc,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ nk))] at z

end QSR.Integration.Ord.AxisField.Lower
