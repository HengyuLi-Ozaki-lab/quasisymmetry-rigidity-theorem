import TableGm
import R3Gm
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShearGm
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 280000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {κ ι : ResidueField O}

theorem R4Gm_test : matchesU nextGm R4Gm=true := by decide +kernel

theorem R4Gm_correct (r : Remaining) (rows : FieldRows h r) :
    Correct (symbolW0q h r) 0 R4Gm := by
  have v := runCode_spec h r (RewriteW0q.rate R3Gm)
  rw [RewriteW0q.rate_spec,R3Gm_zero r rows,map_zero] at v
  rw [←matchesU_spec _ _ R4Gm_test]
  exact v

end QSR.Integration.Ord.AxisField.Lower.ShearGm
