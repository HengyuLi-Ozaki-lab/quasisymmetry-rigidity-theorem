import CombineW4o
import InterpretW4o
import NormW4o
import Cols0W4o
import Cols1W4o
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000
namespace Face4o
open Drift4d Spectrum4j
open Face4m (raw Fil Marks enough outside localTag permitted before afterMap)
open Face4h (b e used chart cube useForm check3 candidate shift mdq mdj alpha beta m0 m1 m2 chartE)

variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {R : Subring K}
variable {σ τ : ℕ → K} {r s A d E x y z : K} {i j k l : ℕ}

def Four (R : Subring K) (τ : ℕ → K) : Prop :=
  Err R (τ 9*τ 10) (τ 13) (τ 13*(polynomial seriesJ).eval τ) ∧
  Err R (τ 9*τ 10) (τ 13) (τ 13*(polynomial seriesQ).eval τ) ∧
  Err R (τ 9*τ 10) (τ 13) (τ 13*(polynomial seriesF).eval τ) ∧
  Err R (τ 9*τ 10) (τ 13) (τ 13*(polynomial seriesG).eval τ)

theorem rows (c : Base139 O σ) (nd : σ 10≠0)
    (mem : ∀ j, j<16 → normalized σ j∈R)
    (rJ : Fil R (σ 9) (σ 10) 3 3 (lowJ.eval (chart σ)))
    (rQ : Fil R (σ 9) (σ 10) 3 3 (lowQ.eval (chart σ)))
    (rF : Fil R (σ 9) (σ 10) 3 3 (loF.eval (chart σ)))
    (rG : Fil R (σ 9) (σ 10) 3 3 (loG.eval (chart σ))) :
    Four R (normalized σ) := by
  have j := secondLine c nd mem verifiedJ (by decide +kernel) (by decide +kernel) rJ
  have q := secondLine c nd mem verifiedQ (by decide +kernel) (by decide +kernel) rQ
  have f := firstLine c nd mem verifiedF (by decide +kernel) (by decide +kernel) rF
  have g := firstLine c nd mem verifiedG (by decide +kernel) (by decide +kernel) rG
  rw [←chartE] at j q f g
  exact ⟨j,q,f,g⟩

theorem column0 (mem : ∀ j, j<16 → τ j∈R) (sq : τ 0^2 = -1)
    (hp : Four R τ) : Err R (τ 9*τ 10) (τ 13) (τ 13*det0.eval τ) := by
  obtain ⟨j,q,f,g⟩ := hp
  refine combine mem sq (l:=tail0s)
    (Err.linear mem (a:=mulJ0s) j (by decide +kernel) (by decide +kernel))
    (Err.linear mem (a:=mulQ0s) q (by decide +kernel) (by decide +kernel))
    (Err.linear mem (a:=mulF0s) f (by decide +kernel) (by decide +kernel))
    (Err.linear mem (a:=mulG0s) g (by decide +kernel) (by decide +kernel))
    rebuild0 (by decide +kernel) ?_
  intro i hi
  interval_cases i
  · exact col0s0
  · exact col0s1
  · exact col0s2
  · exact col0s3
  · exact col0s4

theorem column1 (mem : ∀ j, j<16 → τ j∈R) (sq : τ 0^2 = -1)
    (hp : Four R τ) : Err R (τ 9*τ 10) (τ 13) (τ 13*det1.eval τ) := by
  obtain ⟨j,q,f,g⟩ := hp
  refine combine mem sq (l:=tail1s)
    (Err.linear mem (a:=mulJ1s) j (by decide +kernel) (by decide +kernel))
    (Err.linear mem (a:=mulQ1s) q (by decide +kernel) (by decide +kernel))
    (Err.linear mem (a:=mulF1s) f (by decide +kernel) (by decide +kernel))
    (Err.linear mem (a:=mulG1s) g (by decide +kernel) (by decide +kernel))
    rebuild1 (by decide +kernel) ?_
  intro i hi
  interval_cases i
  · exact col1s0
  · exact col1s1
  · exact col1s2
  · exact col1s3
  · exact col1s4

end Face4o
end QSR.Integration.Ord.AxisField.Lower
