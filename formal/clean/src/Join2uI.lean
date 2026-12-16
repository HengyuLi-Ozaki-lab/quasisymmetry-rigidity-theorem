import Guess2uI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT.U2.GenI
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
attribute [local instance] czW1f
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 150000
variable {O : ValuationSubring K} {σ : ℕ → K} {x y : K} {p q : Data}

def PartAI (r : Raw) (p : Data) : Prop := ∀ {O : ValuationSubring K} {ν : ℕ → K},
  Env2v O ν → Mod O (table ν)
    (Scale2s.sum (jet2vAI ν) (ν 0) (ν 2) (ν 11*ν 3) 9 3 r) p

theorem PartAI.join {r s : Raw} (a : PartAI r p) (b : PartAI s q) :
    PartAI (cat r s) (p.plus q) := by
  intro O ν v
  rw [cat_sum]
  exact (a v).plus (b v)

theorem partAI {r : Raw} (h : matchesU (squash (row jetsAI 9 3 r)) p = true) :
    PartAI r p := by
  intro O ν v
  rw [← matchesU_spec _ _ h]
  have a (i : ℕ) : Correct (table ν) (jet2vAI ν i) (jetsAI i) := by
    rw [←evalJAI]
    exact pval_spec _ (env v).nz _
  exact (row_spec (env v) a 9 3 r).squash (env v)

end QSR.Integration.Ord.AxisField.Lower.PackT.U2.GenI

