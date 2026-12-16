import LowFormBG
import BridgeHAT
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
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
variable {σ : ℕ → K} {s : ℂ} {r : Remaining}

open FourthAT
noncomputable def rawHBG := rowBG deepRawH FourthAT.wtH

theorem orderHBG (a : Physical h s O r σ)
    (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : W h ∈ O) (hu : U h ∈ O) (ht : (X h)⁻¹*k h^2∈O) :
    Tiny134 O ((X h)⁻¹^4) (rawHBG.eval (liftJet h s (FourthAT.scatter h r σ))) := by
  rw [rawHBG,rowBG_read a co]
  have q := FourthAT.readH r rows co st g hw hu ht
  rw [weightH2l,FourthAT.weightH] at q
  have C := (a.scatter co).old
  have D := a.old
  rw [deepRawH_eval,C.a,C.b,C.lam,C.w,C.t,C.c5,C.c6,C.c7,C.c8,C.x0,C.x1,C.x2,C.x3,C.v0,C.v1,C.v2,C.v3,C.at9]
  rw [D.a,D.b,D.lam,D.w,D.t,D.c5,D.c6,D.c7,D.c8,D.x0,D.x1,D.x2,D.x3,D.v0,D.v1,D.v2,D.v3]
  exact q

end QSR.Integration.Ord.AxisField.Lower.OriginAS
