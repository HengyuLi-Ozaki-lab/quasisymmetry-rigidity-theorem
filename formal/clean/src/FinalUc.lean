import Witness196
import TransportUc
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower Third IsLocalRing Time0s Time0t EndW0r FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 42000000
set_option maxRecDepth 80000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {p ψ : Scalar} {m : Mark Ω B ψ}
variable {h : Ready u m} {r : Remaining}
open FastGe Spectrum0x

open Taylor0av SlowUc

theorem reject196 (g : Local196 m r) : False := by
  obtain ⟨⟨H,J,s⟩,O,co,w,x,t,q⟩ := g
  letI : CharZero (ResidueField O) := co.characteristic
  let φ := (putConstant co).comp Complex.ofRealHom
  rcases s with h|h
  · exact SlowUa.exclude0 (CommonTT.rows0 q (map0 h φ))
  exact SlowUa.exclude1 (CommonTT.rows1 q (map1 h φ))

end QSR.Integration
