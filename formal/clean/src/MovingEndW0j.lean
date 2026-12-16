import FaceW0j
import TorqueW0j
import OffsetW0j
import HeadPW0j
import HeadHW0j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {R : ResidueField O}

theorem endMotionW0j (r : Remaining) (rows : FieldRows h r)
    (g : MovingW0j h O η R) : ConeW0j h O := by
  let co := g.co
  letI : CharZero (ResidueField O) := co.characteristic
  have ratio := ratiosW0j r rows g co
  apply torqueW0j co g.st ratio
  by_contra bad
  obtain ⟨C,sq,mL,tiny⟩ := liftOffsetW0j h g co ratio bad
  obtain ⟨z,vz,p⟩ := headPW0j r rows g co sq mL tiny
  have nc : C≠0 := by
    intro e
    rw [e,zero_pow (by decide : 2≠0)] at sq
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr m.a_ne)) sq.symm
  exact stopPW1j g.pos ((map_ne_zero _).mpr nc) p (headHW0j r rows g co sq bad mL vz)

end QSR.Integration.Ord.AxisField.Lower
