import Coeff0ar
import Base0ar
import Jets0ar
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.HarmonicGu
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x PackT HarmonicGt
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 240000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {N κ β η T J : ℝ} {x σ : K}

theorem rates (c : HarmonicGt.Orbit h N κ β η T J x σ) :
    Rates h (realInclusion N) (realInclusion κ) (realInclusion T) (realInclusion J)
      x (realInclusion m.b*σ) := by
  obtain ⟨k2,qs,qw,qx,qt⟩ := leading c
  have dv := (move c).vel qx
  have dt := (move c).angle qt
  rw [rate2,rate1] at dv dt
  exact ⟨k2,qs,qw,qx,dv.1,dv.2,qt,dt.1,dt.2⟩

end QSR.Integration.Ord.AxisField.Lower.HarmonicGu
