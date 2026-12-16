import PolyRTF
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


theorem baseR : connects origR lowerR=true := by decide +kernel

theorem normR_ok : scaleCheck origR normR 4=true := by decide +kernel

theorem mainR_ok : offsetCheck normR mainR quoR=true := by decide +kernel

theorem rowR (r : Remaining) (rows : FieldRows h r) {i : ℂ}
    (hi : i^2= -1) (ne : tilt h i≠0) :
    mainR.read (inputs h r i) = 0 :=
  from_checked r hi ne (n:=4) (correctLower r rows)
    baseR normR_ok mainR_ok

end CommonTF
end QSR.Integration.Ord.AxisField.Lower
