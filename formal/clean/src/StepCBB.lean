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


theorem step8C (c : Stage O R σ) (l : DeepMotion h O η σ) (g : Tangent69 h O η)
    (b : OctBounds O R σ) (cm : Tiny134 O (R^4) (gap8M.eval σ)) (cy : Tiny134 O (R^4) (gap8Y.eval σ))
    (cb : Tiny134 O (R^4) (octB.eval σ)) : Tiny134 O (R^4) (octC.eval σ) := by
  refine cutGiven (m:=gap8M) (y:=gap8Y) (out:=octC) (f:=octCM) (k:=octCY) (p:=(.add (D6 octB)
    (.mul combC octB)))
    c.co c.mem 324 (by decide) cm cy ?_ (check8AtSquare (p:=res8C) c b test8C)
  rw [add_evalHW1j,mul_evalHW1j]
  exact (derivativeBB (p:=octB) l g (by decide +kernel) cb).add (cb.mul (member131 c.mem combC))

end QSR.Integration.Ord.AxisField.Lower.OriginAS
