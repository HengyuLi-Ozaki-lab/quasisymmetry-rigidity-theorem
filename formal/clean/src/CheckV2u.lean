import Convolution2u
import Data2v
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT.U2
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
attribute [local instance] czW1f
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 150000
variable {O : ValuationSubring K} {σ : ℕ → K} {x y : K} {p q : Data}

set_option maxHeartbeats 500000000
theorem same : zeroCheck
    (squash ((outsideD.mul residue).plus (scalingD.mul (runCode P2v)).neg)) = true := by
  decide +kernel

theorem matched {ν : ℕ → K} (v : Env2v O ν) (f3 f4 f5 : K)
    (H : pval (table ν) P2v = ν 4^8*(ν 0^3*f3+ν 0^4*f4+ν 0^5*f5)) :
    ∃ q₁ q₂ q₃ y : K, y ∈ O ∧
      weighted2t (ν 0) (ν 1) ((2*ν 3)^2*ν 2^3) (2*ν 3*ν 2/ν 4) (ν 11*ν 3)
        (ν 2) (N ν 4 dU0) (N ν 5 dU1) (N ν 5 h2s) (N ν 9 f2s) q₁ q₂ q₃ f3 f4 f5 = ν 0^6*y := by
  obtain ⟨qr,qd,qh,rest⟩ := reconstruct v
  exact final_step (env v) v.nz v.iz (N ν 4 dU0) (N ν 5 dU1) (N ν 5 h2s) (N ν 9 f2s)
    qr qd qh f3 f4 f5 _ H _ (pval_spec _ (env v).nz P2v) rest same

end QSR.Integration.Ord.AxisField.Lower.PackT.U2

