import RawW4h
import DrivenW4h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Face4h
open Drift4d

variable {O : ValuationSubring K} {σ : ℕ → K}

theorem boundX (c : Base139 O σ) (h : Bound140 O σ (σ 9)) :
    At O (σ 9) 3 (errX.eval σ) := by
  apply At.parts (k:=2) h
  all_goals apply At.parts (k:=1) h
  all_goals apply At.parts (k:=0) h
  all_goals exact At.base c.mem _

theorem boundZ (c : Base139 O σ) (h : Bound140 O σ (σ 9)) :
    At O (σ 9) 3 (errZ.eval σ) := by
  apply At.parts (k:=2) h
  all_goals apply At.parts (k:=1) h
  all_goals apply At.parts (k:=0) h
  all_goals exact At.base c.mem _

theorem boundP (c : Base139 O σ) (h : Bound140 O σ (σ 9)) :
    At O (σ 9) 3 (errP.eval σ) := by
  apply At.parts (k:=2) h
  all_goals apply At.parts (k:=1) h
  all_goals apply At.parts (k:=0) h
  all_goals exact At.base c.mem _

theorem boundE (c : Base139 O σ) (h : Bound140 O σ (σ 9)) :
    At O (σ 9) 3 (errE.eval σ) := by
  apply At.parts (k:=2) h
  all_goals apply At.parts (k:=1) h
  all_goals apply At.parts (k:=0) h
  all_goals exact At.base c.mem _

theorem boundA (c : Base139 O σ) (h : Bound140 O σ (σ 9)) :
    At O (σ 9) 3 (errA.eval σ) := by
  apply At.parts (k:=2) h
  all_goals apply At.parts (k:=1) h
  all_goals apply At.parts (k:=0) h
  all_goals exact At.base c.mem _

theorem boundD (c : Base139 O σ) (h : Bound140 O σ (σ 9)) :
    At O (σ 9) 3 (errD.eval σ) := by
  apply At.parts (k:=2) h
  all_goals apply At.parts (k:=1) h
  all_goals apply At.parts (k:=0) h
  all_goals exact At.base c.mem _

theorem boundW (c : Base139 O σ) (h : Bound140 O σ (σ 9)) :
    At O (σ 9) 3 (errW.eval σ) := by
  apply At.parts (k:=2) h
  all_goals apply At.parts (k:=1) h
  all_goals apply At.parts (k:=0) h
  all_goals exact At.base c.mem _

theorem boundF (c : Base139 O σ) (h : Bound140 O σ (σ 9)) :
    At O (σ 9) 3 (errF.eval σ) := by
  apply At.parts (k:=2) h
  all_goals apply At.parts (k:=1) h
  all_goals apply At.parts (k:=0) h
  all_goals exact At.base c.mem _


end Face4h
end QSR.Integration.Ord.AxisField.Lower

