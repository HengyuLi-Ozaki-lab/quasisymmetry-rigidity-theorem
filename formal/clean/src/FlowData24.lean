import Assembly22
/-! Magnetic transport only on a closed regular band. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.Target QSR.LocalJet Set
open scoped ContDiff

structure BandFlow (L : Set V) (B : Target.Field) (F : ℝ → V → V) : Prop where
  smooth : ContDiff ℝ ∞ (fun z : ℝ × V => F z.1 z.2)
  zero : ∀ x, F 0 x = x
  add : ∀ x t s, F t (F s x) = F (t+s) x
  stays : ∀ x ∈ L, ∀ t, F t x ∈ L
  velocity : ∀ x ∈ L, ∀ t, HasDerivAt (fun s => F s x) (B (F t x)) t

end QSR.DC.Rate
