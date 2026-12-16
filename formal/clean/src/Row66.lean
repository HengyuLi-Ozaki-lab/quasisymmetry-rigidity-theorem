import Block66
import Filter66
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000

noncomputable def null66 : Term55 :=
  .add (.mul (.lit 4) (.pow (.atom 18) 2)) (.mul (.pow (.atom 0) 6) (.pow (.atom 24) 2))

structure Row66 where
  n : ℕ
  b : ℕ
  C : Term55
  F : Term55
  Q : Term55
  topQ : Form66
  topR : Form66
  edgeR : Form66

noncomputable def Row66.residual (r : Row66) : Term55 :=
  .sub (.mul r.C r.F) (.mul r.Q null66)

noncomputable def Row66.check (r : Row66) : Bool :=
  test66 r.n r.b 1 (runCode r.residual) r.topR r.edgeR &&
  test66 (r.n-4) (r.b-2) 0 (runCode r.Q) r.topQ (.lit 0)

def Row66.limit (r : Row66) {F : Type} [Field F] (ρ : ℕ → F) (y : Fin 10 → F) : Prop :=
  (r.topR.eval ρ + y 9 * r.edgeR.eval ρ) + r.topQ.eval ρ * y 0 = 0

end QSR.Integration.Ord.AxisField.Fast
