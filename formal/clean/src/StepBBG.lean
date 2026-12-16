import SolveBG
import TestBBG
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

theorem SourceBG.stepB (a : SourceBG h O η ρ σ) (d : Pivot10 O ρ σ)
     : Tiny134 O ((ρ^2)^5) (tenB.eval σ) := by
  refine cutGiven (m:=gap10M) (y:=gap10Y) (out:=tenB) (f:=tenBM) (k:=tenBY)
    (p:=(subHW1j (D6 tenySol) (.mul (.lit (11664)) tenqSol))) a.stage.co a.stage.mem 23328 (by decide)
    d.cm d.cy ?_ (a.check (v:=tape10B) check10B)
  have yy := dy10 a.motion a.tangent d.cy
  have cq := d.cq
  rw [gap10Q,subHW1j_eval,mul_evalHW1j,atom_evalHW1j,lit_evalHW1j,Int.cast_ofNat] at cq
  have cl := (cq.mul (show (11664:K)∈O from natCast_mem O.toSubring 11664)).sub yy
  rw [mul_sub,←mul_assoc,show (11664:K)*12=139968 by norm_num,sub_sub_sub_cancel_left] at cl
  rw [subHW1j_eval,mul_evalHW1j,lit_evalHW1j,Int.cast_ofNat]
  exact cl

end QSR.Integration.Ord.AxisField.Lower.OriginAS
