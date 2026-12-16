import QSR.TokamakMixedJet
import QSR.TokamakNormalMatrix

/-! From the six homogeneous equations for the actual three scalar
displacements to the rotation output on the closed physical domain. -/
noncomputable section
namespace QSR.TokamakTaylor
open QSR.CircleElimination Set
open scoped ContDiff

/-- The homogeneous differential equations left after extracting and averaging
the pullbacks of the magnetic covector and volume. -/
structure SixEquations (B R : ℝ) (L : M) (b₁ r f z next : Term) : Prop where
  lowX : ∀ φ p, B * dx (f φ) p = 0
  lowY : ∀ φ p, B * dy (f φ) p = 0
  angular : ∀ φ p, (2*B/R)*(r φ p + dangle f φ p)
    + linR L p * dx (f φ) p + linZ L p * dy (f φ) p = 0
  volume : ∀ φ p, dx (r φ) p + dy (z φ) p = 0
  normalX : ∀ φ p, B*dx (next φ) p + (B/R)*(dangle r φ p - f φ p)
    + b₁ φ p * dx (f φ) p + 2 * linR L p * dx (r φ) p
    + linZ L p * (dy (r φ) p + dx (z φ) p) = 0
  normalY : ∀ φ p, B*dy (next φ) p + (B/R)*dangle z φ p
    + b₁ φ p * dy (f φ) p + linR L p * (dy (r φ) p + dx (z φ) p)
    + 2 * linZ L p * dy (z φ) p = 0

def AxisFirstZero (s : Cyl → ℝ) : Prop :=
  ∀ φ : ℝ, s (φ,(0,0)) = 0 ∧ dir ex s (φ,(0,0)) = 0 ∧ dir ey s (φ,(0,0)) = 0

/-- Lower order vanishing is the induction hypothesis for extracting the physical rows. -/
def PhysicalEquations (B R : ℝ) (L : M) (b₁ : Term) (r f z : Cyl → ℝ) : Prop :=
  ∀ j : ℕ, 2 ≤ j → (∀ i < j, transverseTerm i r = 0 ∧
    transverseTerm i f = 0 ∧ transverseTerm i z = 0) →
    SixEquations B R L b₁ (transverseTerm j r) (transverseTerm j f)
      (transverseTerm j z) (transverseTerm (j+1) f)

private theorem base_zero {s : Cyl → ℝ} (h : AxisFirstZero s) (j : ℕ) (hj : j < 2) :
    transverseTerm j s = 0 := by
  funext φ p
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact (transverseTerm_zero_apply s φ p).trans (h φ).1
  · rw [transverseTerm_one_apply, (h φ).2.1, (h φ).2.2]
    simp

/-- This step needs no analyticity and gives all mixed derivatives at each mark
from the six equations alone, once the true first jet and normal matrix are given. -/
theorem physical_rows_give_full_jets {U : Set Cyl} (hu : IsOpen U)
    (axis : ∀ φ : ℝ, (φ,(0,0)) ∈ U) {r f z : Cyl → ℝ}
    (hr : ContDiffOn ℝ ∞ r U) (hf : ContDiffOn ℝ ∞ f U) (hz : ContDiffOn ℝ ∞ z U)
    (br : AxisFirstZero r) (bf : AxisFirstZero f) (bz : AxisFirstZero z)
    {B R a : ℝ} (hB : B ≠ 0) (hR : R ≠ 0) {C L : M}
    (hC : C.det ≠ 0) (ha : a ≠ 0) (matrix : L = C * (a • (!![0, -1; 1, 0] : M)) * C⁻¹)
    {b₁ : Term} (eqs : PhysicalEquations B R L b₁ r f z) (φ : ℝ) (n : ℕ) :
    iteratedFDeriv ℝ n r (φ,(0,0)) = 0 ∧ iteratedFDeriv ℝ n f (φ,(0,0)) = 0 ∧
    iteratedFDeriv ℝ n z (φ,(0,0)) = 0 := by
  obtain ⟨htr, hdet⟩ := normal_matrix_of_conjugate_quarter_turn hC ha matrix
  have terms := transverse_flatness hB hR htr hdet b₁
    (fun j => transverseTerm j r) (fun j => transverseTerm j f) (fun j => transverseTerm j z)
    (fun j hj => ⟨base_zero br j hj, base_zero bf j hj, base_zero bz j hj⟩) (by
      intro j hj ih
      have rows := eqs j hj ih
      exact ⟨transverseTerm_homogeneous j f, transverseTerm_homogeneous j z,
        transverseTerm_differentiable j f, transverseTerm_differentiable j z,
        transverseTerm_contDiff_two (j+1) f, rows.lowX, rows.lowY, rows.angular,
        rows.volume, rows.normalX, rows.normalY⟩)
  exact ⟨full_jet_zero_of_transverse_terms hu hr axis (fun j => (terms j).1) φ n,
    full_jet_zero_of_transverse_terms hu hf axis (fun j => (terms j).2.1) φ n,
    full_jet_zero_of_transverse_terms hu hz axis (fun j => (terms j).2.2) φ n⟩

#print axioms physical_rows_give_full_jets
end QSR.TokamakTaylor

namespace QSR.Target
open QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.TokamakTaylor
open QSR.CircleElimination Set Function Filter
open scoped ContDiff Topology

/-- Conditional T0 for the original fields, with all geometry preceding
coefficient extraction explicit. Full flatness is a consequence of the inputs. -/
theorem analytic_tokamak_physical_rows_give_output
    {Ω : Set V} {B u H ref : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (ana : AnalyticOnNhd ℝ B Ω) {a o x : V} (ha : a ≠ 0) (hx : x ∈ Ω)
    {coord : V → Cyl} {frame : ℝ → Cyl →L[ℝ] V} {φ₀ : ℝ} (mark : coord x = (φ₀,(0,0)))
    (hc : ContDiffAt ℝ ∞ coord x) (hfr : ContDiffAt ℝ ∞ frame (coord x).1)
    {U : Set Cyl} (hu : IsOpen U) (axis : ∀ φ : ℝ, (φ,(0,0)) ∈ U)
    {r f z : Cyl → ℝ}
    (hr : ContDiffOn ℝ ∞ r U) (hf : ContDiffOn ℝ ∞ f U) (hz : ContDiffOn ℝ ∞ z U)
    (br : AxisFirstZero r) (bf : AxisFirstZero f) (bz : AxisFirstZero z)
    {B₀ R μ : ℝ} (hB : B₀ ≠ 0) (hR : R ≠ 0) {C L : M} (hC : C.det ≠ 0) (hμ : μ ≠ 0)
    (matrix : L = C * (μ • (!![0, -1; 1, 0] : M)) * C⁻¹)
    {b₁ : Term} (rows : PhysicalEquations B₀ R L b₁ r f z)
    (displacement : H =ᶠ[𝓝 x] fun y =>
      y + frame (coord y).1 (r (coord y), f (coord y), z (coord y)))
    (href : ContDiffAt ℝ ∞ ref x)
    (push : B ∘ H =ᶠ[𝓝 x] fun y => fderiv ℝ H y (ref y))
    (comm : variation (K a o) ref =ᶠ[𝓝 x] 0) :
    ∃ c : ℝ, c ≠ 0 ∧ (∀ y ∈ closure Ω, K a o y = c • u y) ∧
      StrongQS Ω B p (fun y => c * ψ y) (K a o) ∧ Killing Ω (K a o) := by
  have flat := physical_rows_give_full_jets hu axis hr hf hz br bf bz hB hR hC hμ matrix rows φ₀
  have nh := hu.mem_nhds (mark ▸ axis φ₀ : coord x ∈ U)
  obtain ⟨hH, jet⟩ := tokamak_cylindrical_chart_identity_jet hc hfr
    (hr.contDiffAt nh) (hf.contDiffAt nh) (hz.contDiffAt nh)
    (fun n => mark ▸ (flat n).1) (fun n => mark ▸ (flat n).2.1)
    (fun n => mark ▸ (flat n).2.2) displacement
  exact analytic_tokamak_chart_gives_output ho he hq ana ha hx hH href jet push comm

#print axioms analytic_tokamak_physical_rows_give_output
end QSR.Target
