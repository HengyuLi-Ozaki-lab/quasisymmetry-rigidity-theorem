import FeedTF
import DropTF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTF
open FaceZ





open Time0s Time0t EndW0r CommonTB

variable {E s ρ x y : K} {d v w a b : ResidueField O}


open FastGe

variable {i : ℂ} {p : Frame h O (eps h i) s ρ d}
    {χ A B C : ResidueField O}

theorem Flight.vanish (z : Flight p i χ A B C) (r : Remaining) (rows : FieldRows h r)
    (xi : Bound0y.tag m r= -31/2) (nc : χ≠0) (pd : PosIW1i d) (sd : PosIW1i (2-d)) :
    A=0 ∧ B=0 ∧ C=0 := by
  have ne := right_ne_zero_of_mul (show eps h i*tilt h i≠0 by rw [z.part];exact one_ne_zero)
  exact rankDrop r rows xi z.hi ne nc pd sd z.transport (z.transfer r)

end CommonTF
end QSR.Integration.Ord.AxisField.Lower
