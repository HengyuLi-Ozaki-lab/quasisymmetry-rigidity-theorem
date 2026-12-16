import SolveBG
import TestDBG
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

theorem SourceBG.stepD (a : SourceBG h O η ρ σ) (d : Pivot10 O ρ σ)
    (cf : Tiny134 O ((ρ^2)^5) (tenF.eval σ)) : Tiny134 O ((ρ^2)^5) (tenD.eval σ) := by
  refine cutGiven (m:=gap10M) (y:=gap10Y) (out:=tenD) (f:=tenDM) (k:=tenDY)
    (p:=(subHW1j (D6 tenF) (.mul (.lit (14)) tenF))) a.stage.co a.stage.mem 972 (by decide)
    d.cm d.cy ?_ (a.check (v:=tape10D) check10D)
  exact shiftBG (p:=tenF) a.motion a.tangent (by decide +kernel) cf 14

end QSR.Integration.Ord.AxisField.Lower.OriginAS
