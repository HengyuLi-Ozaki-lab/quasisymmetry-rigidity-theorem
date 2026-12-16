import Bounds138
import TestC138
import TestH138
import TestG138
import TestXVU138
import TestYPRJ138
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


variable {O : ValuationSubring K} {σ : ℕ → K} {s : K}
variable (co : ConstantsIn O) (c : Base138 O σ) (b : Bound138 O σ s)
include co c b

theorem fitC138 : Tiny134 O s (((4:ℤ):K)*fullP133.eval σ - linC138.eval σ) := by
  have g : Tiny134 O s (gapC138.eval σ) := by
    unfold gapC138
    apply gap_small138 b <;> exact noise_zero138 co c _ _ _ _ _ _
  exact cmp_small138 co c b (n:=4) (by decide) testC138 g

theorem fitH138 : Tiny134 O s (((4:ℤ):K)*fullH133.eval σ - ((3:ℤ):K)*linH138.eval σ) := by
  have g : Tiny134 O s (gapH138.eval σ) := by
    unfold gapH138
    apply gap_small138 b <;> exact noise_zero138 co c _ _ _ _ _ _
  exact cmp_small138 co c b (n:=4) (by decide) testH138 g

theorem fitG138 : Tiny134 O s (((4:ℤ):K)*fullG133.eval σ - ((12:ℤ):K)*σ 2*linG138.eval σ) := by
  have g : Tiny134 O s (gapG138.eval σ) := by
    unfold gapG138
    apply gap_small138 b <;> exact noise_zero138 co c _ _ _ _ _ _
  exact cmp_small138 co c b (n:=4) (by decide) testG138 g

theorem fitX138 : Tiny134 O s ((diff131 drive131 varX138).eval σ - linX138.eval σ) := by
  have g : Tiny134 O s (gapX138.eval σ) := by
    unfold gapX138
    apply gap_small138 b <;> exact noise_zero138 co c _ _ _ _ _ _
  exact cmp_small138 co c b (n:=8) (by decide) testX138 g

theorem fitV138 : Tiny134 O s ((diff131 drive131 varV138).eval σ - linV138.eval σ) := by
  have g : Tiny134 O s (gapV138.eval σ) := by
    unfold gapV138
    apply gap_small138 b <;> exact noise_zero138 co c _ _ _ _ _ _
  exact cmp_small138 co c b (n:=2) (by decide) testV138 g

theorem fitU138 : Tiny134 O s ((diff131 drive131 varU138).eval σ - linU138.eval σ) := by
  have g : Tiny134 O s (gapU138.eval σ) := by
    unfold gapU138
    apply gap_small138 b <;> exact noise_zero138 co c _ _ _ _ _ _
  exact cmp_small138 co c b (n:=4) (by decide) testU138 g

theorem fitY138 : Tiny134 O s ((diff131 drive131 varY138).eval σ - linY138.eval σ) := by
  have g : Tiny134 O s (gapY138.eval σ) := by
    unfold gapY138
    apply gap_small138 b <;> exact noise_zero138 co c _ _ _ _ _ _
  exact cmp_small138 co c b (n:=4) (by decide) testY138 g

theorem fitP138 : Tiny134 O s ((diff131 drive131 varP138).eval σ - linP138.eval σ) := by
  have g : Tiny134 O s (gapP138.eval σ) := by
    unfold gapP138
    apply gap_small138 b <;> exact noise_zero138 co c _ _ _ _ _ _
  exact cmp_small138 co c b (n:=1) (by decide) testP138 g

theorem fitR138 : Tiny134 O s ((diff131 drive131 varR138).eval σ - linR138.eval σ) := by
  have g : Tiny134 O s (gapR138.eval σ) := by
    unfold gapR138
    apply gap_small138 b <;> exact noise_zero138 co c _ _ _ _ _ _
  exact cmp_small138 co c b (n:=1) (by decide) testR138 g

theorem fitJ138 : Tiny134 O s ((diff131 drive131 varJ138).eval σ - linJ138.eval σ) := by
  have g : Tiny134 O s (gapJ138.eval σ) := by
    unfold gapJ138
    apply gap_small138 b <;> exact noise_zero138 co c _ _ _ _ _ _
  exact cmp_small138 co c b (n:=1) (by decide) testJ138 g

end QSR.Integration.Ord.AxisField.Lower
