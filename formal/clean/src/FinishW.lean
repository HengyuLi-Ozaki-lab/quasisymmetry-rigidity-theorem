import ReductionV
import CombineW
import BlockW1
import BlockW2
import BlockW3
import BlockW4
import BlockW6
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000

open QSR.Integration.Ord.AxisField.Lower.PackT
variable (h0 : compute equationsT1 planT1_0 = mW0)
variable (h5 : compute equationsT1 planT1_5 = mW5)
variable (h7 : compute equationsT1 planT1_7 = mW7)
variable (h8 : compute equationsT1 planT1_8 = mW8)
variable (h9 : compute equationsT1 planT1_9 = mW9)
include h0 h5 h7 h8 h9

theorem remainingW : inspectPlan equationsT1 totalT1 rhsT1 = true :=
  assembleW h0 blockW1 blockW2 blockW3 blockW4 h5 blockW6 h7 h8 h9

theorem traceW (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
      FieldRows h r ∧ Selected80 h 0 ∧ (∃! P, Seven h (Lead.system m.a m.b m.lam r) P) ∧
      Algebra.trdeg ℂ (intrinsic h) = 1 ∧ EndsW0j h ∧
      ∀ O : ValuationSubring K, ConstantsIn O → Third.k h∉O → X h∉O → W h∈O →
        GainsN1s h O ∧ EndpointW0r h r O :=
  conditional_trace157 (remainingW h0 h5 h7 h8 h9) w

theorem tangentW (w : Witness80 1) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
      FieldRows h r ∧ Selected80 h 1 ∧ Transcendental ℂ (W h) ∧
      CurvatureTwo h ∧ EndsW1o h ∧
      (∀ O : ValuationSubring K, (∀ z ∈ FW1g h, z∈O) → Reduces O (Third.k h)⁻¹ 0 → TangentT1 h O) ∧
      ∃ O : ValuationSubring K, (∀ z ∈ FW1g h, z∈O) ∧ Reduces O (Third.k h)⁻¹ 0 ∧ TangentT1 h O :=
  conditional_tangent157 (remainingW h0 h5 h7 h8 h9) w

end QSR.Integration
