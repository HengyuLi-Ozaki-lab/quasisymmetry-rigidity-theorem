import Final0as
import ProjectGe
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ReadingTi
open QSR.Target QSR.LocalJet Third IsLocalRing Time0s Time0t EndW0r FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 24000000
set_option maxRecDepth 70000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s α : K} {D : Derivation ℂ K K} {q ν b c : ℂ}

structure Reader (h : Ready u m) (O : ValuationSubring K) (s α : K)
    (D : Derivation ℂ K K) (q ν b c : ℂ) where
  clock : Normal0as.Clock (intrinsic h) O s D
  ma : α∈intrinsic h
  ra : Reduces O α 0
  na : α≠0
  rate : Reduces O (s*D α/α) (putConstant clock.co q)
  small : Reduces O (s^2/α) 0
  read : K →ₗ[ℂ] ℂ
  tiny : ∀ {x}, Reduces O (x/α) 0 → ∀ {y}, (y=s ∨ y=α) → read (x*y)=0
  kill : ∀ {x}, x∈intrinsic h → read (s*D x)=ν*read x
  sa : read (s*α)=b
  aa : read (α^2)=c
  ss : read (s^2)=0
  unit : read 1=0
  rs : read s=0

def Reader.approx (p : Reader h O s α D q ν b c) (x : K) (x₀ x₁ xq : ℂ) : Prop :=
  Reduces O ((x-FastGe.c x₀-FastGe.c x₁*s)/α) (putConstant p.clock.co xq)

end QSR.Integration.Ord.AxisField.Lower.ReadingTi
