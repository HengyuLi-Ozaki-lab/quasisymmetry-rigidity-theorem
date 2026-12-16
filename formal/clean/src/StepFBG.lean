import SolveBG
import TestFBG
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

variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ R : K}
variable {σ : ℕ → K}

theorem SourceBG.stepF (a : SourceBG h O η ρ σ) (d : Pivot10 O ρ σ)
    (cb : Tiny134 O ((ρ^2)^5) (tenB.eval σ)) (cc : Tiny134 O ((ρ^2)^5) (tenC.eval σ)) : Tiny134 O ((ρ^2)^5) (tenF.eval σ) := by
  refine cutGiven (m:=gap10M) (y:=gap10Y) (out:=tenF) (f:=tenFM) (k:=tenFY)
    (p:=(.add (subHW1j (D6 tenC) (.mul (.lit (12)) tenC))
    (.mul octCF tenB))) a.stage.co a.stage.mem 5832 (by decide)
    d.cm d.cy ?_ (a.check (v:=tape10F) check10F)
  rw [add_evalHW1j,mul_evalHW1j]
  exact (shiftBG (p:=tenC) a.motion a.tangent (by decide +kernel) cc 12).add
    (cb.mul (member131 a.stage.mem octCF))

end QSR.Integration.Ord.AxisField.Lower.OriginAS
