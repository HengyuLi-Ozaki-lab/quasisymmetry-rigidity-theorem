import MeasuredW4h
import CheckRawW4h
import EliminateW4h
import JetGW4h
import JetHW4h
import JetJW4h
import VerifyW4h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Face4h
open Drift4d

variable {O : ValuationSubring K} {τ σ : ℕ → K} {M : IntermediateField ℂ K} {A r s : K}

theorem Law.results (h : Law O A r s τ) (c : Transport4c.Clock O M r)
    (m : ∀ j, τ j ∈ M) :
    At O A 3 (lowG.eval τ) ∧ At O A 3 (lowQ.eval τ) ∧ At O A 3 (lowJ.eval τ) := by
  have g := h.reduce jetG (h.ascend c m goodF h.start) (errorG h.pts)
  have v := h.reduce jetH (h.ascend c m goodG g) (errorH h.pts)
  have q := h.cancel jetQ g v
  have j := h.reduce jetJ ((h.ascend c m goodQ q).add (q.mul (member131 h.pts.mem shift))) (errorJ h.pts)
  exact ⟨g,q,j⟩

theorem chartE (σ : ℕ → K) : chart σ 13 = Transport4c.base σ := by
  rw [Transport4c.base,pow_two]
  rfl

theorem obtainLaw (c : Base139 O σ) (a : Limits140 O σ) (graph : GraphW4a O σ)
    (sys : Drift4d.System O M r σ)
    (law : ∀ j, j < 16 → r*δ (σ j)=(drive131 j).eval σ) :
    Law O (σ 9) r (b.eval σ) (chart σ) := by
  have h := graph.2.1.toBound140
  exact measuredLaw c h a law sys.1
    (readCube c okF (boundF c h))
    (readCube c okX (boundX c h))
    (readCube c okZ (boundZ c h))
    (readCube c okP (boundP c h))
    (readCube c okE (boundE c h))
    (readCube c okA (boundA c h))
    (readCube c okD (boundD c h))
    (readCube c okW (boundW c h))

end Face4h
end QSR.Integration.Ord.AxisField.Lower

