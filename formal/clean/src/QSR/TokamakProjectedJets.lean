import QSR.TokamakDisplacementData
import QSR.TokamakNormalReference
import QSR.TokamakTensorTransport

/-! From a single re-labelled physical flow and its conserved volume and
magnetic one-form to full jets of its measured cylindrical displacements. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.CircleElimination QSR.TokamakTaylor Set Filter Function
open scoped Topology ContDiff

theorem tokamak_projected_flow_full_jets {K : Set Plane} (ok : IsOpen K) (center : (0:Plane)∈K)
    {R period B₀ : ℝ} (rp : R ≠ 0) (per : period ≠ 0) (regular : ∀ p∈K, R+p.1 ≠ 0)
    {F : Cyl → V} {B : Field} (frame : TokamakPolarFrame) (o : V) (v : Plane → Cyl)
    (data : TokamakDisplacementData period K (frame.displacement o R F))
    (ref : TokamakNormalReferenceData K R v B₀)
    (actual : ∀ φ, ∀ p ∈ K, generatorChartVolume F (φ,p) = generatorChartVolume F (0,p) ∧
      (∀ d : Cyl, B (F (φ,p)) ⬝ᵥ fderiv ℝ F (φ,p) d = B (F (0,p)) ⬝ᵥ fderiv ℝ F (0,p) d) ∧
      fderiv ℝ F (φ,p) (v p) = B (F (φ,p))) :
    let X := frame.displacement o R F
    ∀ φ : ℝ, ∀ n : ℕ, iteratedFDeriv ℝ n (fun q => (X q).1) (φ,(0,0)) = 0 ∧
      iteratedFDeriv ℝ n (fun q => (X q).2.1) (φ,(0,0)) = 0 ∧
      iteratedFDeriv ℝ n (fun q => (X q).2.2) (φ,(0,0)) = 0 := by
  let X := frame.displacement o R F
  let r := fun q : Cyl => (X q).1
  let f := fun q : Cyl => (X q).2.1
  let z := fun q : Cyl => (X q).2.2
  have sr : ContDiffOn ℝ ∞ r (univ ×ˢ K) := data.smooth.fst
  have sf : ContDiffOn ℝ ∞ f (univ ×ˢ K) := data.smooth.snd.fst
  have sz : ContDiffOn ℝ ∞ z (univ ×ˢ K) := data.smooth.snd.snd
  have matrix (φ : ℝ) (p : Plane) (hp : p ∈ K) := by
    have nb := (isOpen_univ.prod ok).mem_nhds (show (φ,p) ∈ (univ : Set ℝ) ×ˢ K from ⟨trivial,hp⟩)
    have germ : F =ᶠ[𝓝 (φ,p)] tokamakFrameMap R o frame.n frame.radial frame.azimuthal r f z :=
      Filter.Eventually.of_forall (congrFun (frame.frame_map_displacement o R F).symm)
    exact tokamak_chart_jacobian_of_frame_germ R o frame.n germ (frame.radial_deriv φ)
      (frame.azimuthal_deriv φ) ((sr.contDiffAt nb).differentiableAt (by simp))
      ((sf.contDiffAt nb).differentiableAt (by simp)) ((sz.contDiffAt nb).differentiableAt (by simp))
      (regular p hp)
  obtain ⟨vol,cov⟩ := tokamak_cylinder_invariants_of_frame_factorization regular
    (fun φ => (frame.frame_matrix φ).1) (fun φ => (frame.frame_matrix φ).2.trans (frame.frame_matrix 0).2.symm)
    matrix actual
  have rows := physicalEquations_of_invariant_pullbacks ok center per regular ref.brSmooth ref.btSmooth
    ref.bzSmooth sr sf sz data.means.1 data.means.2.1 data.means.2.2 data.seam ref.refFixed vol cov ref.axisField
    (fun φ p => ⟨(ref.normalField φ p).1,rfl,(ref.normalField φ p).2⟩)
  exact physical_rows_give_full_jets (isOpen_univ.prod ok) (fun t => ⟨trivial,center⟩)
    sr sf sz data.base.1 data.base.2.1 data.base.2.2 ref.axialSpeed rp ref.nonsingular ref.frequency
    ref.normalMatrix rows

#print axioms tokamak_projected_flow_full_jets
end QSR.Target
