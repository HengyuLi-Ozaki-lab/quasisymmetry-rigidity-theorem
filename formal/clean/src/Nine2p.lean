import Combine2p
import Bridge2o
import Block0P2p
import Block1P2p
import Block2P2p
import Block3P2p
import Block4P2p
import Block5P2p
import Block6P2p
import Block7P2p
import Block8P2p
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000

namespace PackT
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K}

theorem nine2p : inspectPlan2o equations2o total2o rhs2o = true :=
  assemble2p block_0_2p block_1_2p block_2_2p block_3_2p block_4_2p block_5_2p block_6_2p block_7_2p block_8_2p

theorem bridge2p (rows : FieldRows h r) (co : ConstantsIn O)
    {v t p c q z : ResidueField O}
    (g : Tangent69 h O (X h)⁻¹) (ik : Reduces O (k h)⁻¹ 0)
    (mw : W h ∈ O) (mu : U h ∈ O) (f : FaceW2 h O co v t p c q z)
    :
    Reduces O ((X h)⁻¹ ^ 4 * readW0q h r rhs2o) 0 := by
  exact bridge2o h r rows co g ik mw mu f nine2p

end PackT
end QSR.Integration.Ord.AxisField.Lower
