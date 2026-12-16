import Integral2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

theorem strip2l {O : ValuationSubring K} {η q l : K} (ne : η ≠ 0)
    (t : Tiny134 O (η^3) q) (u : Tiny134 O (η^3) (q-η*l)) :
    Tiny134 O (η^2) l := by
  have v := t.sub u
  rw [sub_sub_cancel] at v
  unfold Tiny134 at v ⊢
  rwa [pow_succ',mul_div_mul_left _ _ ne] at v

end QSR.Integration.Ord.AxisField.Lower
