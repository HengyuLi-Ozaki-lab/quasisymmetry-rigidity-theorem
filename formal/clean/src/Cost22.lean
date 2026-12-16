import Assembly21

noncomputable section
namespace QSR.DC.Rate
open QSR.LocalJet QSR.Target QSR.FrontCarleman QSR.Weighted MeasureTheory

def cost (L : Set V) (q χ : Smooth) (b t : ℝ) (f : Scalar) :=
  QSR.Weighted.energy volume L (tag q b) χ.value f t

theorem cost_nonneg (L : Set V) (q χ : Smooth) (b t : ℝ) (f : Scalar) :
    0 ≤ cost L q χ b t f := energy_nonneg t

def jetSq (U : Target.Field) (x : V) :=
  ∑ i : Idx, ∑ j : Idx, (fieldJet U x i j)^2

end QSR.DC.Rate
