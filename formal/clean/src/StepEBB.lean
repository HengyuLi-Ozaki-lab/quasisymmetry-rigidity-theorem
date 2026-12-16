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


theorem step8E (c : Stage O R σ) (l : DeepMotion h O η σ) (g : Tangent69 h O η)
    (cm : Tiny134 O (R^4) (gap8M.eval σ)) (cy : Tiny134 O (R^4) (gap8Y.eval σ))
    (cd : Tiny134 O (R^4) (octD.eval σ)) : Tiny134 O (R^4) (octE.eval σ) := by
  refine cutGiven (m:=gap8M) (y:=gap8Y) (out:=octE) (f:=octEM) (k:=octEY) (p:=(subHW1j (D6 octD) (.mul (.lit (12)) octD)))
    c.co c.mem 1 (by decide) cm cy ?_ (check8Ord (p:=res8E) c test8E)
  exact shiftBB (p:=octD) l g (by decide +kernel) cd 12


end QSR.Integration.Ord.AxisField.Lower.OriginAS
