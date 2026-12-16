import TestR2uI
import TestD2uI
import TestH2uI
import AllF2uI
import Cancel2u
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT.U2.GenI
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
attribute [local instance] czW1f
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 150000
variable {O : ValuationSubring K} {σ : ℕ → K} {x y : K} {p q : Data}

noncomputable def NAI (ν : ℕ → K) (m : ℕ) (d : Data) :=
  Scale2s.sum (jet2vAI ν) (ν 0) (ν 2) (ν 11 * ν 3) m d.d d.p

theorem tablesAI {ν : ℕ → K} (v : Env2v O ν) :
    Mod O (table ν) (NAI ν 4 dU0) rowRAI ∧ Mod O (table ν) (NAI ν 5 dU1) rowDAI ∧
    Mod O (table ν) (NAI ν 5 h2s) rowHAI ∧ Mod O (table ν) (NAI ν 9 f2s) rowFAI := by
  rw [←matchesU_spec _ _ testRAI,←matchesU_spec _ _ testDAI,←matchesU_spec _ _ testHAI]
  exact ⟨(concrete_specAI v 4 dU0).squash (env v), (concrete_specAI v 5 dU1).squash (env v),
    (concrete_specAI v 5 h2s).squash (env v), fullFAI v⟩

end QSR.Integration.Ord.AxisField.Lower.PackT.U2.GenI

