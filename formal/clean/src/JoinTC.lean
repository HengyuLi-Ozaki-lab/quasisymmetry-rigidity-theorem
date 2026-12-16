import CoreTC
import DeepTC
import RestTC
import LoATC
import LoBTC
import LoCTC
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
namespace CommonTC
open FaceZ





variable {η z : K} {Z : ResidueField O}

theorem join (s : Env O η z Z) :
    Gr O η z 4 2
      (allGW0m s.a s.c s.l s.w s.p5 s.p6 s.p7 s.p8 s.p9 s.p10 s.p11 s.p12 s.p13 s.p14 s.p15 s.p16 s.k s.t s.x s.d s.f s.g s.v s.p s.q s.r - s.k^2*s.w^3*(gForceW0m s.a s.c s.l s.p6 s.p7 s.p8 s.p10 s.p13 s.p15))
      ((faceCore s.a₀ s.c₀ s.l₀ s.w₀ s.p6₀ s.p8₀ s.x₀ s.d₀ s.f₀ s.v₀ s.p₀ s.q₀ Z) +
      (faceDeep s.a₀ s.w₀ s.t₀ s.x₀ s.d₀ s.f₀ s.g₀ s.v₀ s.p₀ s.q₀ s.r₀ Z) +
      (faceLo3 s.a₀ s.w₀ s.p6₀ s.p9₀ s.p12₀ s.k₀ s.x₀ s.d₀) +
      (faceLo4 s.a₀ s.c₀ s.l₀ s.w₀ s.p5₀ s.p6₀ s.k₀ s.x₀) +
      (faceLo5 s.a₀ s.c₀ s.l₀ s.w₀ s.p6₀ s.p7₀ s.p8₀ s.p11₀ s.p14₀ s.k₀ s.x₀ s.d₀) +
      (faceLo6 s.c₀ s.w₀ s.p8₀ s.k₀)) := by
  have a := (((((((((((pickCore s).add (pickDeep s)).add (pickLeft s)).add (pickRight s)).add (pickLo0 s)).add (pickLo1 s)).add (pickLo2 s)).add (pickLo3 s)).add (pickLo4 s)).add (pickLo5 s)).add (pickLo6 s))
  unfold allGW0m
  simp only [add_zero] at a
  convert a using 1
  ring

end CommonTC
end QSR.Integration.Ord.AxisField.Lower
