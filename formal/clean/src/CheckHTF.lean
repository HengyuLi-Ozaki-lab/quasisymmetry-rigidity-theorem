import PolyHTF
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
variable {w x t : ℂ} {r : Remaining}


theorem baseH : connects origH liftH=true := by decide +kernel

theorem normH_ok : scaleCheck origH normH 5=true := by decide +kernel

theorem mainH_ok : offsetCheck normH mainH quoH=true := by decide +kernel

theorem rowH (r : Remaining) (rows : FieldRows h r) {i : ℂ}
    (hi : i^2= -1) (ne : tilt h i≠0) :
    mainH.read (inputs h r i) = 0 :=
  from_checked r hi ne (n:=5) (liftH_ok r rows)
    baseH normH_ok mainH_ok

end CommonTF
end QSR.Integration.Ord.AxisField.Lower
