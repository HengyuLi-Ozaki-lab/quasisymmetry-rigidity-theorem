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


theorem step8B (c : Stage O R σ) (l : DeepMotion h O η σ) (g : Tangent69 h O η)
    (b : OctBounds O R σ) (cm : Tiny134 O (R^4) (gap8M.eval σ)) (cy : Tiny134 O (R^4) (gap8Y.eval σ))
    (cq : Tiny134 O (R^4) (gap8Q.eval σ)) : Tiny134 O (R^4) (octB.eval σ) := by
  refine cutGiven (m:=gap8M) (y:=gap8Y) (out:=octB) (f:=octBM) (k:=octBY) (p:=(subHW1j (D6 octySol) (.mul (.lit (1944)) octqSol)))
    c.co c.mem 648 (by decide) cm cy ?_ (check8AtSquare (p:=res8B) c b test8B)
  have yy := dy8 l g cy
  rw [gap8Q,subHW1j_eval,mul_evalHW1j,atom_evalHW1j,lit_evalHW1j,Int.cast_ofNat] at cq
  have cl := (cq.mul (show (1944:K)∈O from natCast_mem O.toSubring 1944)).sub yy
  rw [mul_sub,←mul_assoc,show (1944:K)*2=3888 by norm_num,sub_sub_sub_cancel_left] at cl
  rw [subHW1j_eval,mul_evalHW1j,lit_evalHW1j,Int.cast_ofNat]
  exact cl

end QSR.Integration.Ord.AxisField.Lower.OriginAS
