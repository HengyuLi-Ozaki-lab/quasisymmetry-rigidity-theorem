import Integral2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 95000000
set_option maxRecDepth 110000
attribute [local instance] czW1f

theorem clear2l {O : ValuationSubring K} {r a m b q f : K} {M Q : ResidueField O} (ne : r≠0)
    (sm : Tiny134 O (r^2) f) (ma : a∈O) (rm : Reduces O m M) (nm : M≠0) (rq : Reduces O q Q)
    (eq : a*f=r*(m*b+r*q)) :
    Reduces O (r⁻¹*b) (-Q/M) := by
  have red := smulW1f (show Reduces O (f/r^2) 0 from sm) ma
  have u : f/r^2*a = m*(r⁻¹*b)+q := by
    field_simp
    linear_combination r*eq
  rw [u] at red
  have v := (red.sub rq).div rm nm
  rwa [add_sub_cancel_right,zero_sub,mul_div_cancel_left₀ _ (rm.nonzero nm)] at v

end QSR.Integration.Ord.AxisField.Lower
