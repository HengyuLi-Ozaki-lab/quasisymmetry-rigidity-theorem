import Assembly40

/-! The homogeneous vertical error at weight n+1. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
variable {F : Type} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k j : F}
    (f : Fiber d k j)

inductive Cut : ℕ → F → Prop
  | low {n : ℕ} {x : F} (h : f.W n x) : Cut n x
  | slope {n : ℕ} {x : F} (h : f.W n x) : Cut n (f.s*x)
  | angle {n : ℕ} {x : F} (h : f.W n x) : Cut (n+1) (f.ell*x)
  | add {n : ℕ} {x y : F} (a : Cut n x) (b : Cut n y) : Cut n (x+y)

end QSR.Integration.Ord.AxisField.Fiber
