import TapeBB
import OctDiffBB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000

open CutBB
noncomputable def tape8B : Tape :=
  .sub (.sub (.sub (.term (.mul (.lit (648)) (subHW1j (D6 octySol) (.mul (.lit (1944)) octqSol))))
    (.pair octBM gap8M)) (.pair octBY gap8Y)) (.term (.mul (.lit (648)) octB))

theorem check8B : clean 8 tape8B=true := by decide +kernel

theorem test8B {O : ValuationSubring K} {σ : ℕ → K} {ρ : K}
    (c : CutBB.At O σ ρ) :
    Tiny134 O ((ρ^2)^4) (res8B.eval σ) := by
  rw [←pow_mul]
  exact c.sound check8B

end QSR.Integration.Ord.AxisField.Lower.OriginAS
