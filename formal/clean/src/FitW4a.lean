import BoundW4a
import TestCHDW4a
import TestGW4a
import TestQJW4a
import TestRKW4a
import TestTLYW4a
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000



variable {O : ValuationSubring K} {σ : ℕ → K} {s : K}
variable (co : ConstantsIn O) (c : Base139 O σ) (b : BoundW4a O σ s)
include co c b

theorem fitCW4a :
    Tiny134 O s (inCW4a.eval σ - outCW4a.eval σ) := by
  apply cmpW4a c b testCW4a
  unfold gapCW4a
  apply gapW4a c b
  · exact emptyW4a O σ
  · exact emptyW4a O σ
  · exact emptyW4a O σ
  · exact voidW4a O σ
  · exact voidW4a O σ
  · exact emptyW4a O σ
  · exact emptyW4a O σ
  · exact emptyW4a O σ
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  all_goals exact pert_bound140 c b.toBound140 _ _ _ _ _

theorem fitHW4a :
    Tiny134 O s (inHW4a.eval σ - outHW4a.eval σ) := by
  apply cmpW4a c b testHW4a
  unfold gapHW4a
  apply gapW4a c b
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · exact emptyW4a O σ
  · exact emptyW4a O σ
  · exact voidW4a O σ
  · exact voidW4a O σ
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · exact emptyW4a O σ
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  all_goals exact pert_bound140 c b.toBound140 _ _ _ _ _

theorem fitGW4a :
    Tiny134 O s (inGW4a.eval σ - outGW4a.eval σ) := by
  apply cmpW4a c b testGW4a
  unfold gapGW4a
  apply gapW4a c b
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · exact noise_zero139 co c _ _ _ _ _ _
  · exact voidW4a O σ
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  all_goals exact pert_bound140 c b.toBound140 _ _ _ _ _

theorem fitDW4a :
    Tiny134 O s (inDW4a.eval σ - outDW4a.eval σ) := by
  apply cmpW4a c b testDW4a
  unfold gapDW4a
  apply gapW4a c b
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · exact emptyW4a O σ
  · exact emptyW4a O σ
  · exact voidW4a O σ
  · exact voidW4a O σ
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · exact emptyW4a O σ
  · exact emptyW4a O σ
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  all_goals exact pert_bound140 c b.toBound140 _ _ _ _ _

theorem fitQW4a :
    Tiny134 O s (inQW4a.eval σ - outQW4a.eval σ) := by
  apply cmpW4a c b testQW4a
  unfold gapQW4a
  apply gapW4a c b
  · exact emptyW4a O σ
  · exact emptyW4a O σ
  · exact emptyW4a O σ
  · exact voidW4a O σ
  · exact voidW4a O σ
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · exact emptyW4a O σ
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  all_goals exact pert_bound140 c b.toBound140 _ _ _ _ _

theorem fitJW4a :
    Tiny134 O s (inJW4a.eval σ - outJW4a.eval σ) := by
  apply cmpW4a c b testJW4a
  unfold gapJW4a
  apply gapW4a c b
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · exact emptyW4a O σ
  · exact noise_zero139 co c _ _ _ _ _ _
  · exact noise_zero139 co c _ _ _ _ _ _
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  all_goals exact pert_bound140 c b.toBound140 _ _ _ _ _

theorem fitRW4a :
    Tiny134 O s (inRW4a.eval σ - outRW4a.eval σ) := by
  apply cmpW4a c b testRW4a
  unfold gapRW4a
  apply gapW4a c b
  · exact emptyW4a O σ
  · exact emptyW4a O σ
  · exact emptyW4a O σ
  · exact voidW4a O σ
  · exact voidW4a O σ
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · exact emptyW4a O σ
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  all_goals exact pert_bound140 c b.toBound140 _ _ _ _ _

theorem fitKW4a :
    Tiny134 O s (inKW4a.eval σ - outKW4a.eval σ) := by
  apply cmpW4a c b testKW4a
  unfold gapKW4a
  apply gapW4a c b
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · exact emptyW4a O σ
  · exact noise_zero139 co c _ _ _ _ _ _
  · exact noise_zero139 co c _ _ _ _ _ _
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  all_goals exact pert_bound140 c b.toBound140 _ _ _ _ _

theorem fitTW4a :
    Tiny134 O s (inTW4a.eval σ - outTW4a.eval σ) := by
  apply cmpW4a c b testTW4a
  unfold gapTW4a
  apply gapW4a c b
  · exact emptyW4a O σ
  · exact emptyW4a O σ
  · exact emptyW4a O σ
  · exact voidW4a O σ
  · exact voidW4a O σ
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · exact emptyW4a O σ
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  all_goals exact pert_bound140 c b.toBound140 _ _ _ _ _

theorem fitLW4a :
    Tiny134 O s (inLW4a.eval σ - outLW4a.eval σ) := by
  apply cmpW4a c b testLW4a
  unfold gapLW4a
  apply gapW4a c b
  · exact emptyW4a O σ
  · exact emptyW4a O σ
  · exact emptyW4a O σ
  · exact noise_zero139 co c _ _ _ _ _ _
  · exact noise_zero139 co c _ _ _ _ _ _
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  all_goals exact pert_bound140 c b.toBound140 _ _ _ _ _

theorem fitYW4a :
    Tiny134 O s (inYW4a.eval σ - outYW4a.eval σ) := by
  apply cmpW4a c b testYW4a
  unfold gapYW4a
  apply gapW4a c b
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · exact emptyW4a O σ
  · exact noise_zero139 co c _ _ _ _ _ _
  · exact noise_zero139 co c _ _ _ _ _ _
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  · apply pertW4a c b
    all_goals first | exact voidW4a O σ | exact noise_zero139 co c _ _ _ _ _ _
  all_goals exact pert_bound140 c b.toBound140 _ _ _ _ _

end QSR.Integration.Ord.AxisField.Lower
