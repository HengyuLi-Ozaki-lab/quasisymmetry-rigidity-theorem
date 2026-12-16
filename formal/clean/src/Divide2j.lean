import Common2j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

theorem divide2j {O : ValuationSubring K} {η E r f u : K} (ne : η≠0)
    (nr : r≠0) (he : η=r*E) (mE : E∈O)
    (sm : Tiny134 O η f) (eq : 8*f=r*u) : Reduces O u 0 := by
  have g := smulW1f (show Reduces O (f/η) 0 from sm)
    (O.toSubring.mul_mem (show (8:K)∈O from natCast_mem _ 8) mE)
  have b : f/η*(8*E)=u := by
    rw [div_mul_eq_mul_div]
    apply (div_eq_iff ne).mpr
    linear_combination E*eq - u*he
  rwa [b] at g

end QSR.Integration.Ord.AxisField.Lower
