import SolveBG
import TestEBG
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

theorem SourceBG.stepE (a : SourceBG h O η ρ σ) (d : Pivot10 O ρ σ)
    (cd : Tiny134 O ((ρ^2)^5) (tenD.eval σ)) : Tiny134 O ((ρ^2)^5) (tenE.eval σ) := by
  refine cutGiven (m:=gap10M) (y:=gap10Y) (out:=tenE) (f:=tenEM) (k:=tenEY)
    (p:=(subHW1j (D6 tenD) (.mul (.lit (12)) tenD))) a.stage.co a.stage.mem 243 (by decide)
    d.cm d.cy ?_ (a.check (v:=tape10E) check10E)
  exact shiftBG (p:=tenD) a.motion a.tangent (by decide +kernel) cd 12

end QSR.Integration.Ord.AxisField.Lower.OriginAS
