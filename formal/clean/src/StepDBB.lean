import StepsBB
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
variable {h : Ready u m} {O : ValuationSubring K} {η R : K}
variable {σ : ℕ → K}


theorem step8D (c : Stage O R σ) (l : DeepMotion h O η σ) (g : Tangent69 h O η)
    (cm : Tiny134 O (R^4) (gap8M.eval σ)) (cy : Tiny134 O (R^4) (gap8Y.eval σ))
    (cf : Tiny134 O (R^4) (octF.eval σ)) : Tiny134 O (R^4) (octD.eval σ) := by
  refine cutGiven (m:=gap8M) (y:=gap8Y) (out:=octD) (f:=octDM) (k:=octDY) (p:=(subHW1j (D6 octF) (.mul (.lit (14)) octF)))
    c.co c.mem 27 (by decide) cm cy ?_ (check8Ord (p:=res8D) c test8D)
  exact shiftBB (p:=octF) l g (by decide +kernel) cf 14

end QSR.Integration.Ord.AxisField.Lower.OriginAS
