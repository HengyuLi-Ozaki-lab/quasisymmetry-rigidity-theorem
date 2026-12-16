import QSR.Local
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Concrete Cartesian formulation of Revision 4. Smooth extensions need only be
smooth on an open neighborhood of the closed set. All metric operations below
use the standard Euclidean dot product on three coordinates. -/
noncomputable section
namespace QSR.Target

open Matrix Set QSR.LocalJet
open scoped ContDiff

abbrev Scalar := V → ℝ
abbrev Field := V → V

def SmoothNear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Set V) (f : V → F) : Prop :=
  ∃ U : Set V, IsOpen U ∧ s ⊆ U ∧ ContDiffOn ℝ ∞ f U

def modelTorus : Set V :=
  {x | (Real.sqrt ((x 0)^2 + (x 1)^2) - 2)^2 + (x 2)^2 ≤ 1}

def SmoothEquivOn (s t : Set V) : Prop :=
  ∃ f g : Field, SmoothNear s f ∧ SmoothNear t g ∧
    MapsTo f s t ∧ MapsTo g t s ∧ LeftInvOn g f s ∧ LeftInvOn f g t

/-- A local smooth defining function with the negative side inside Ω. -/
def DefinesBoundary (Ω : Set V) (x : V) (ρ : Scalar) : Prop :=
  ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0 ∧
    ∃ U : Set V, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ ρ U ∧
      ∀ y ∈ U, (y ∈ Ω ↔ ρ y < 0)

structure Domain (Ω : Set V) : Prop where
  isOpen : IsOpen Ω
  isConnected : IsConnected Ω
  bounded : Bornology.IsBounded Ω
  boundary : ∀ x ∈ frontier Ω, ∃ ρ, DefinesBoundary Ω x ρ
  torus : SmoothEquivOn modelTorus (closure Ω)

structure Equilibrium (Ω : Set V) (B : Field) (p : Scalar) : Prop where
  smoothB : SmoothNear (closure Ω) B
  smoothP : SmoothNear (closure Ω) p
  divZero : ∀ x ∈ Ω, (fieldJet B x).trace = 0
  force : ∀ x ∈ Ω, curl (fieldJet B x) ×₃ B x = grad p x
  tangent : ∀ x ∈ frontier Ω, ∀ ρ, DefinesBoundary Ω x ρ → fderiv ℝ ρ x (B x) = 0
  nonzero : ∀ x ∈ closure Ω, B x ≠ 0

/-- A regular embedding of the period-2π circle specified by its periodic lift. -/
def AxisParam (γ : ℝ → V) : Prop :=
  ContDiff ℝ ∞ γ ∧ (∀ t, deriv γ t ≠ 0) ∧
    ∀ s t, γ s = γ t ↔ ∃ k : ℤ, s = t + (k : ℝ) * (2 * Real.pi)

def NormalDefinite (ψ : Scalar) (x tangent : V) : Prop :=
  let Q := fun v : V => (fderiv ℝ (grad ψ) x v) ⬝ᵥ v
  (∀ v : V, v ≠ 0 → tangent ⬝ᵥ v = 0 → 0 < Q v) ∨
    (∀ v : V, v ≠ 0 → tangent ⬝ᵥ v = 0 → Q v < 0)

structure Flux (Ω : Set V) (B : Field) (p ψ : Scalar) : Prop where
  smoothFlux : SmoothNear (closure Ω) ψ
  fieldTangent : ∀ x ∈ Ω, B x ⬝ᵥ grad ψ x = 0
  boundaryConstant : ∃ c : ℝ, ∀ x ∈ frontier Ω, ψ x = c
  axis : ∃ γ : ℝ → V, AxisParam γ ∧ range γ ⊆ Ω ∧
    (∀ x ∈ closure Ω, grad ψ x = 0 ↔ x ∈ range γ) ∧
    ∀ t, NormalDefinite ψ (γ t) (deriv γ t)
  pressureProfile : ∃ P : ℝ → ℝ, ∀ x ∈ closure Ω, p x = P (ψ x)

structure StrongQS (Ω : Set V) (B : Field) (p ψ : Scalar) (u : Field) : Prop where
  flux : Flux Ω B p ψ
  smoothU : SmoothNear (closure Ω) u
  nontrivial : ∃ x ∈ closure Ω, u x ≠ 0
  divZero : ∀ x ∈ Ω, (fieldJet u x).trace = 0
  crossEq : ∀ x ∈ Ω, B x ×₃ u x = grad ψ x
  covectorEq : ∀ x ∈ Ω,
    curl (fieldJet B x) ×₃ u x + grad (fun y => u y ⬝ᵥ B y) x = 0

def Killing (Ω : Set V) (u : Field) : Prop :=
  ∀ x ∈ closure Ω, strain (fieldJet u x) = 0

def ConjectureA : Prop :=
  ∀ (Ω : Set V) (B : Field) (p : Scalar), Domain Ω → Equilibrium Ω B p →
    (∃ (ψ : Scalar) (u : Field), StrongQS Ω B p ψ u) →
    ∃ (ψK : Scalar) (uK : Field), StrongQS Ω B p ψK uK ∧ Killing Ω uK

#print ConjectureA

end QSR.Target
