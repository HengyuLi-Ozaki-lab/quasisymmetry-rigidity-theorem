import Bounds139
import TestCH139
import TestG139
import TestUMN139
import TestXVBRJ139
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


variable {O : ValuationSubring K} {σ : ℕ → K} {s : K}
variable (co : ConstantsIn O) (c : Base139 O σ) (b : Bound139 O σ s)
include co c b

theorem fitC139 : Tiny134 O s (((4:ℤ):K)*fullP133.eval σ - linC139.eval σ) := by
  have g : Tiny134 O s (gapC139.eval σ) := by
    unfold gapC139
    apply gap_small139 b <;> exact noise_zero139 co c _ _ _ _ _ _
  exact cmp_small139 co c b (n:=1) (by decide) testC139 g

theorem fitH139 : Tiny134 O s (((4:ℤ):K)*fullH133.eval σ - ((3:ℤ):K)*linH139.eval σ) := by
  have g : Tiny134 O s (gapH139.eval σ) := by
    unfold gapH139
    apply gap_small139 b <;> exact noise_zero139 co c _ _ _ _ _ _
  exact cmp_small139 co c b (n:=1) (by decide) testH139 g

theorem fitG139 : Tiny134 O s (((4:ℤ):K)*fullG133.eval σ - ((12:ℤ):K)*σ 2*linG139.eval σ) := by
  have g : Tiny134 O s (gapG139.eval σ) := by
    unfold gapG139
    apply gap_small139 b <;> exact noise_zero139 co c _ _ _ _ _ _
  exact cmp_small139 co c b (n:=1) (by decide) testG139 g

theorem fitU139 : Tiny134 O s ((diff131 drive131 varU139).eval σ - linU139.eval σ) := by
  have g : Tiny134 O s (gapU139.eval σ) := by
    unfold gapU139
    apply gap_small139 b <;> exact noise_zero139 co c _ _ _ _ _ _
  exact cmp_small139 co c b (n:=1) (by decide) testU139 g

theorem fitM139 : Tiny134 O s ((diff131 drive131 varM139).eval σ - linM139.eval σ) := by
  have g : Tiny134 O s (gapM139.eval σ) := by
    unfold gapM139
    apply gap_small139 b <;> exact noise_zero139 co c _ _ _ _ _ _
  exact cmp_small139 co c b (n:=1) (by decide) testM139 g

theorem fitN139 : Tiny134 O s ((diff131 drive131 varN139).eval σ - linN139.eval σ) := by
  have g : Tiny134 O s (gapN139.eval σ) := by
    unfold gapN139
    apply gap_small139 b <;> exact noise_zero139 co c _ _ _ _ _ _
  exact cmp_small139 co c b (n:=1) (by decide) testN139 g

theorem fitX139 : Tiny134 O s ((diff131 drive131 varX139).eval σ - linX139.eval σ) := by
  have g : Tiny134 O s (gapX139.eval σ) := by
    unfold gapX139
    apply gap_small139 b <;> exact noise_zero139 co c _ _ _ _ _ _
  exact cmp_small139 co c b (n:=1) (by decide) testX139 g

theorem fitV139 : Tiny134 O s ((diff131 drive131 varV139).eval σ - linV139.eval σ) := by
  have g : Tiny134 O s (gapV139.eval σ) := by
    unfold gapV139
    apply gap_small139 b <;> exact noise_zero139 co c _ _ _ _ _ _
  exact cmp_small139 co c b (n:=1) (by decide) testV139 g

theorem fitB139 : Tiny134 O s ((diff131 drive131 varB139).eval σ - linB139.eval σ) := by
  have g : Tiny134 O s (gapB139.eval σ) := by
    unfold gapB139
    apply gap_small139 b <;> exact noise_zero139 co c _ _ _ _ _ _
  exact cmp_small139 co c b (n:=1) (by decide) testB139 g

theorem fitR139 : Tiny134 O s ((diff131 drive131 varR139).eval σ - linR139.eval σ) := by
  have g : Tiny134 O s (gapR139.eval σ) := by
    unfold gapR139
    apply gap_small139 b <;> exact noise_zero139 co c _ _ _ _ _ _
  exact cmp_small139 co c b (n:=1) (by decide) testR139 g

theorem fitJ139 : Tiny134 O s ((diff131 drive131 varJ139).eval σ - linJ139.eval σ) := by
  have g : Tiny134 O s (gapJ139.eval σ) := by
    unfold gapJ139
    apply gap_small139 b <;> exact noise_zero139 co c _ _ _ _ _ _
  exact cmp_small139 co c b (n:=1) (by decide) testJ139 g


end QSR.Integration.Ord.AxisField.Lower
