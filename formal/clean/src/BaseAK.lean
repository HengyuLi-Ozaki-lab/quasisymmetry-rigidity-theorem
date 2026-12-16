import SlopeAK
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.MixedAK
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH
variable {a b r z x y N : K} {A U C L₀ J H R₀ : ResidueField O}


theorem base {T W L J : K} {l j : ResidueField O} (hz : Reduces O z n)
    (hT : Reduces O T t) (hW : Reduces O W w) (hL : Reduces O L l) (hJ : Reduces O J j) :
    Reduces O (h0 z T W L) (h0 n t w l) ∧ Reduces O (b0 z T W L J) (b0 n t w l j) := by
  unfold h0 b0 mu qu bu dm
  constructor
  · convert ((((((num O 2).mul hz).mul hT).sub (((num O 60).mul hz).mul hW)).sub ((num O 4).mul hT)).add ((num O 120).mul hW)) using 1 <;> push_cast <;> ring
  · convert (((((((((num O 576).neg).mul hJ).mul hz).add (((num O 16384).mul hL).mul hz)).sub (((num O 346).mul hz).mul hT)).add (((num O 2452).mul hz).mul hW)).sub ((num O 396).mul hT)).sub ((num O 5480).mul hW)) using 1 <;> push_cast <;> ring
end QSR.Integration.Ord.AxisField.Lower.MixedAK
