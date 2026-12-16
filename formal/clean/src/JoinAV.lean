import ToolsAV
import DefsAU
import DirsAW
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.EulerAV
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {i j k l : ℤ} {n p : ℕ} {x y a b c d f r s : ResidueField O}

open JointAR StationAV RawAP RawAU FourthAT ChainAW


theorem Top.join (hx : Top h O η i x a b) (hy : Top h O η j y c d) (e : i=j) :
    Top h O η i (x+y) (a+c) (b+d) := by
  subst j
  exact hx.add hy

theorem Top.diff (hx : Top h O η i x a b) (hy : Top h O η j y c d) (e : i=j) :
    Top h O η i (x-y) (a-c) (b-d) := by
  subst j
  exact hx.sub hy

theorem Eigen.join (hx : Eigen h O η i x) (hy : Eigen h O η j y) (e : i=j) :
    Eigen h O η i (x+y) := by
  subst j
  exact hx.add hy

theorem Eigen.diff (hx : Eigen h O η i x) (hy : Eigen h O η j y) (e : i=j) :
    Eigen h O η i (x-y) := by
  subst j
  exact hx.sub hy

end QSR.Integration.Ord.AxisField.Lower.EulerAV
