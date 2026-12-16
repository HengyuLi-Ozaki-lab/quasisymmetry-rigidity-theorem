import PowerBE
import SoundBE
import TestPBE
import TestHBE
import TestGBE
import TestBBE
import TestCBE
import TestFBE
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 3200000000
set_option maxRecDepth 235000
namespace ZeroBE

open CutBB
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ R S T : K} {σ : ℕ → K}

theorem defects (v : Stage O R σ) {D : K} (b : Bound O σ ρ D S) :
    Defects O σ (ρ^9*(D^2*S)) := by
  refine ⟨?_,?_,?_,b.sound testB,b.sound testC,b.sound testF⟩
  · rw [resP,subHW1j_eval,mul_evalHW1j]
    apply b.pull testP
    rw [factorP_val,mul_div_cancel_left₀ _ v.nz]
    exact O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem
      (natCast_mem O.toSubring 8) (O.pow_mem (v.mem 0) _)) (O.pow_mem (v.mem 2) _)) (O.pow_mem (v.mem 14) _)
  · rw [resH,subHW1j_eval,mul_evalHW1j]
    apply b.pull testH
    rw [factorH_val,mul_div_cancel_left₀ _ v.nz]
    exact O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem
      (natCast_mem O.toSubring 24) (O.pow_mem (v.mem 0) _)) (O.pow_mem (v.mem 2) _)) (O.pow_mem (v.mem 14) _)
  · rw [resG,subHW1j_eval,mul_evalHW1j]
    apply b.pull testG
    rw [factorG_val,mul_div_cancel_left₀ _ v.nz]
    exact O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem
      (natCast_mem O.toSubring 16) (O.pow_mem (v.mem 0) _)) (O.pow_mem (v.mem 2) _)) (O.pow_mem (v.mem 14) _)

end ZeroBE
end QSR.Integration.Ord.AxisField.Lower.OriginAS
