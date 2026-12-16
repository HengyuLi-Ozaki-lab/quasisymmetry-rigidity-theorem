import TestR2u
import TestD2u
import TestH2u
import AllF2u
import Cancel2u
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT.U2
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
attribute [local instance] czW1f
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 150000
variable {O : ValuationSubring K} {σ : ℕ → K} {x y : K} {p q : Data}

noncomputable def N (ν : ℕ → K) (m : ℕ) (d : Data) :=
  Scale2s.sum (jet2v ν) (ν 0) (ν 2) (ν 11 * ν 3) m d.d d.p

theorem tables {ν : ℕ → K} (v : Env2v O ν) :
    Mod O (table ν) (N ν 4 dU0) rowR ∧ Mod O (table ν) (N ν 5 dU1) rowD ∧
    Mod O (table ν) (N ν 5 h2s) rowH ∧ Mod O (table ν) (N ν 9 f2s) rowF := by
  rw [←matchesU_spec _ _ testR,←matchesU_spec _ _ testD,←matchesU_spec _ _ testH]
  exact ⟨(concrete_spec v 4 dU0).squash (env v), (concrete_spec v 5 dU1).squash (env v),
    (concrete_spec v 5 h2s).squash (env v), fullF v⟩

end QSR.Integration.Ord.AxisField.Lower.PackT.U2

