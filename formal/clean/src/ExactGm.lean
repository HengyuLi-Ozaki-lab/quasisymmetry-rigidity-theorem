import R4Gm

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShearGm
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 40000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

theorem R3Gm_exact : readW0q h r R3Gm=δ^[3] (read55 h r Left.L376) := by
  have c := runCode_spec h r (equationsT1 1)
  rw [cacheV_correct] at c
  change Correct _ (readW0q h r outR3W0q) _ at c
  rw [equalR3W0q] at c
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg]
  exact zero_spec ((runCode_spec h r R3Gm).plus c.neg) (basis_ne h r) R3Gm_test

theorem R4Gm_exact : Correct (symbolW0q h r) (δ^[4] (read55 h r Left.L376)) R4Gm := by
  have v := runCode_spec h r (RewriteW0q.rate R3Gm)
  rw [RewriteW0q.rate_spec,R3Gm_exact] at v
  rw [←matchesU_spec _ _ R4Gm_test]
  exact v

end QSR.Integration.Ord.AxisField.Lower.ShearGm
