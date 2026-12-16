import QSR.Release2.a3_product.principal_phase
import QSR.Release2.front_coupling.physical_weight

/-! Actual Cartesian divergence-form and phase fields. -/
noncomputable section
namespace QSR.Divergence
open QSR.LocalJet QSR.ProductPhase QSR.FrontCarleman QSR.FrontCarleman.Smooth

abbrev MatrixField := Coefficients
abbrev VectorField := Components
def Symmetric (A : MatrixField) := ∀ i j,A i j=A j i
def aGrad (A : MatrixField) (f : Smooth) (i : Fin 3) : Smooth :=
  total fun j => A i j * D j f
def divergence (v : VectorField) := total fun i => D i (v i)
def DA (A : MatrixField) (f : Smooth) := divergence (aGrad A f)
def along (v : VectorField) (f : Smooth) := total fun i => v i * D i f
def energy (A : MatrixField) (f : Smooth) := along (aGrad A f) f
def phaseB (A : MatrixField) (φ : Smooth) := energy A φ
def phaseC (A : MatrixField) (φ : Smooth) := DA A φ
def twist (A : MatrixField) (φ w : Smooth) := total fun i =>
  total fun j => aGrad A w i * D i (aGrad A φ j) * D j w
def driftA (A : MatrixField) (φ w : Smooth) := total fun i =>
  total fun j => along (aGrad A φ) (A i j) * D i w * D j w
def gradBulk (A : MatrixField) (φ w : Smooth) :=
  cn 4 * twist A φ w - cn 2 * driftA A φ w
def rateB (A : MatrixField) (φ : Smooth) := along (aGrad A φ) (phaseB A φ)
def evenPart (A : MatrixField) (τ : ℝ) (φ w : Smooth) :=
  DA A w + cn (τ^2) * phaseB A φ * w
def oddPart (A : MatrixField) (τ : ℝ) (φ w : Smooth) :=
  cn (-τ) * (cn 2 * along (aGrad A φ) w + phaseC A φ * w)
end QSR.Divergence
