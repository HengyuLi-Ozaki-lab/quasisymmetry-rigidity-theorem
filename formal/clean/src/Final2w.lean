import CheckV2u
import Proof2v
import Final2v
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 60000000
set_option maxRecDepth 150000
attribute [local instance] czW1f

theorem finite2w : Finite2v := by
  intro O ν v a S z L f3 f4 f5
  exact PackT.U2.matched v f3 f4 f5 (PackT.hp2v (PackT.U2.table ν) v.nz)

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase

theorem witness_narrow2w (w : Witness80 2) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
    FieldRows h r ∧ Selected80 h 2 ∧ Narrow2v h r :=
  witness_narrow2v finite2w w

end QSR.Integration
