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
noncomputable def tape8C : Tape :=
  .sub (.sub (.sub (.term (.mul (.lit (324)) (.add (D6 octB)
    (.mul combC octB))))
    (.pair octCM gap8M)) (.pair octCY gap8Y)) (.term (.mul (.lit (324)) octC))

theorem check8C : clean 8 tape8C=true := by decide +kernel

theorem test8C {O : ValuationSubring K} {σ : ℕ → K} {ρ : K}
    (c : CutBB.At O σ ρ) :
    Tiny134 O ((ρ^2)^4) (res8C.eval σ) := by
  rw [←pow_mul]
  exact c.sound check8C

end QSR.Integration.Ord.AxisField.Lower.OriginAS
