import Errors140
import TestCHD140
import TestG140
import TestJK140
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

variable {O : ValuationSubring K} {σ : ℕ → K} {s t x y : K}
variable (co : ConstantsIn O) (c : Base139 O σ) (b : Bound140 O σ s)
include co c b

theorem fitC140 :
    Tiny134 O (s^2) (((4:ℤ):K)*fullP133.eval σ - linC140.eval σ) := by
  have g : Tiny134 O (s^2) (gapC140.eval σ) := by
    unfold gapC140
    apply gap_small140 c b
    all_goals first | exact pert_bound140 c b _ _ _ _ _ | exact noise_zero139 co c _ _ _ _ _ _
  exact cmp_small140 c b testC140 g

theorem fitH140 :
    Tiny134 O (s^2) (((4:ℤ):K)*fullH133.eval σ - linH140.eval σ) := by
  have g : Tiny134 O (s^2) (gapH140.eval σ) := by
    unfold gapH140
    apply gap_small140 c b
    all_goals first | exact pert_bound140 c b _ _ _ _ _ | exact noise_zero139 co c _ _ _ _ _ _
  exact cmp_small140 c b testH140 g

theorem fitG140 :
    Tiny134 O (s^2) (((4:ℤ):K)*fullG133.eval σ - linG140.eval σ) := by
  have g : Tiny134 O (s^2) (gapG140.eval σ) := by
    unfold gapG140
    apply gap_small140 c b
    all_goals first | exact pert_bound140 c b _ _ _ _ _ | exact noise_zero139 co c _ _ _ _ _ _
  exact cmp_small140 c b testG140 g

theorem fitD140 :
    Tiny134 O (s^2) ((diff131 drive131 linC140).eval σ - linD140.eval σ) := by
  have g : Tiny134 O (s^2) (gapD140.eval σ) := by
    unfold gapD140
    apply gap_small140 c b
    all_goals first | exact pert_bound140 c b _ _ _ _ _ | exact noise_zero139 co c _ _ _ _ _ _
  exact cmp_small140 c b testD140 g

theorem fitJ140 :
    Tiny134 O (s^2) ((diff131 drive131 obsQ140).eval σ - linJ140.eval σ) := by
  have g : Tiny134 O (s^2) (gapJ140.eval σ) := by
    unfold gapJ140
    apply gap_small140 c b
    all_goals first | exact pert_bound140 c b _ _ _ _ _ | exact noise_zero139 co c _ _ _ _ _ _
  exact cmp_small140 c b testJ140 g

theorem fitK140 :
    Tiny134 O (s^2) ((diff131 drive131 obsR140).eval σ - linK140.eval σ) := by
  have g : Tiny134 O (s^2) (gapK140.eval σ) := by
    unfold gapK140
    apply gap_small140 c b
    all_goals first | exact pert_bound140 c b _ _ _ _ _ | exact noise_zero139 co c _ _ _ _ _ _
  exact cmp_small140 c b testK140 g

end QSR.Integration.Ord.AxisField.Lower
