import PairGe
import BindGe
import SlopeRGe
import SlopeHGe
import SlopeJGe

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGe
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 100000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w t : ℂ} {r : Remaining}

theorem Center.reject (s : Center h r O w t) (rows : FieldRows h r)
    (g : Position h O w w t) (e : g.θ=0) (z : g.S=0)
    (q : ℚ) (dv : g.d = (q:ℂ)) (bound : 2*q≤1)
    (n : g.U≠0 ∨ g.T≠0) : False := by
  have mt := as_member s.st.rt
  have ok := s.fixed_frac g e z
  exact halfSlope (Complex.ofReal_ne_zero.mpr m.a_ne) s.nw s.nt q dv bound
    (readSlopeR r g s.nw ok (rowR_small r rows s.st.base mt))
    (readSlopeH r g s.nw ok (rowH_small r rows s.st.base mt))
    (readSlopeJ r g s.nw ok (rowJ_small r rows s.st.base mt)) n

end QSR.Integration.Ord.AxisField.Lower.FastGe
