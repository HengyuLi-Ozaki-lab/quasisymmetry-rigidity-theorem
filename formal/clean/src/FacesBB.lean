import GradedBB
import OctDiffBB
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

theorem gradeBBB : pureBB initialB=true ∧ massBB initialB=4 := by decide +kernel

theorem readBBB :
    check dblBB 9 0 4 (subHW1j octB (mapForm pullBB initialB))=true := by decide +kernel

theorem gradeCBB : pureBB initialC=true ∧ massBB initialC=6 := by decide +kernel

theorem readCBB :
    check dblBB 9 0 6 (subHW1j octC (mapForm pullBB initialC))=true := by decide +kernel

theorem gradeFBB : pureBB initialF=true ∧ massBB initialF=7 := by decide +kernel

theorem readFBB :
    check dblBB 9 0 7 (subHW1j octF (mapForm pullBB initialF))=true := by decide +kernel

theorem gradeEBB : pureBB initialE=true ∧ massBB initialE=8 := by decide +kernel

theorem readEBB :
    check dblBB 9 0 8 (subHW1j octE (mapForm pullBB initialE))=true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower.OriginAS
