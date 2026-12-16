import RegularW4d
import CenterW4d
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Drift4d

variable {r t x z p U V T H μ ν A : K} {O : ValuationSubring K} {m n : ResidueField O}

theorem Regular.traces (h : Regular r t x z p U V T H μ ν)
    (c : Center O r x z p) (a : Reduces O (μ/A^2) m) (b : Reduces O (ν/A^2) n) :
    Reduces O (H/A^2) (2*m+n) ∧
    Reduces O (head r t H (T*x+p*U) (T*z+p*V) z p / A^2) ((-5)*m+(-2)*n) := by
  constructor
  · rw [←h.row,add_div,mul_div_assoc,mul_div_assoc (second z p)]
    simpa only [one_mul] using (c.a.mul a).add (c.b.mul b)
  · rw [←h.row',add_div,mul_div_assoc,mul_div_assoc (right r x z p)]
    exact (c.l.mul a).add (c.d.mul b)

variable {σ : ℕ → K}

theorem slow_aw (c : Base139 O σ) (eq : Transport4c.Rates σ r) (da : D r (σ 2) = 0) :
    Reduces O (D r (σ 2*σ 11)) 0 := by
  have dw : D r (σ 11) = Transport4c.base σ*Transport4c.drift σ := eq.w
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,da,mul_zero,add_zero,dw]
  have a := Reduces.self (⟨_,c.mem 2⟩ : O)
  have b := Reduces.self (⟨_,(Transport4c.low_coeff c).2⟩ : O)
  simpa only [zero_mul,mul_zero] using a.mul ((Transport4c.scale_base c).2.mul b)

end Drift4d
end QSR.Integration.Ord.AxisField.Lower

