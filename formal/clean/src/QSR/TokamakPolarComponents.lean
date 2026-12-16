import QSR.TokamakPolarPhase
import QSR.TokamakFrameDerivative
import Mathlib.Analysis.NormedSpace.OperatorNorm.Prod

/-! Exact extraction of the three physical displacement components of a map into the
rotating orthonormal cylindrical frame. -/
noncomputable section
namespace QSR.Target.TokamakPolarFrame
open QSR.Target QSR.LocalJet QSR.TokamakTaylor QSR.CircleElimination Matrix
open scoped ContDiff Topology

def componentMap (f : TokamakPolarFrame) (φ : ℝ) : V →L[ℝ] Cyl :=
  (dotCLM (f.radial φ)).prod ((dotCLM (f.azimuthal φ)).prod (dotCLM f.n))

def reconstruct (f : TokamakPolarFrame) (φ : ℝ) : Cyl →L[ℝ] V :=
  (ContinuousLinearMap.fst ℝ ℝ Plane).smulRight (f.radial φ) +
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane)).smulRight (f.azimuthal φ) +
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane)).smulRight f.n

theorem componentMap_apply (f : TokamakPolarFrame) (φ : ℝ) (v : V) :
    f.componentMap φ v = (f.radial φ ⬝ᵥ v, f.azimuthal φ ⬝ᵥ v, f.n ⬝ᵥ v) := rfl

theorem reconstruct_apply (f : TokamakPolarFrame) (φ : ℝ) (c : Cyl) :
    f.reconstruct φ c = c.1 • f.radial φ + c.2.1 • f.azimuthal φ + c.2.2 • f.n := rfl

theorem reconstruct_componentMap (f : TokamakPolarFrame) (φ : ℝ) (v : V) :
    f.reconstruct φ (f.componentMap φ v) = v := by
  simpa only [reconstruct_apply,componentMap_apply,← rotated_e2] using (f.rotated φ).components v

theorem componentMap_reconstruct (f : TokamakPolarFrame) (φ : ℝ) (c : Cyl) :
    f.componentMap φ (f.reconstruct φ c) = c := by
  obtain ⟨rr,tt,nr,nt,rt,_⟩ := f.frame_vectors φ
  rw [componentMap_apply,reconstruct_apply]
  simp [dotProduct_add,dotProduct_smul,rr,tt,f.unitN,nr,nt,rt,dotProduct_comm (f.radial φ) f.n,
    dotProduct_comm (f.azimuthal φ) f.n,dotProduct_comm (f.azimuthal φ) (f.radial φ)]

theorem radial_smooth (f : TokamakPolarFrame) : ContDiff ℝ ∞ f.radial :=
  (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

theorem azimuthal_smooth (f : TokamakPolarFrame) : ContDiff ℝ ∞ f.azimuthal :=
  (Real.contDiff_sin.neg.smul contDiff_const).add (Real.contDiff_cos.smul contDiff_const)

theorem cylinder_smooth (f : TokamakPolarFrame) (o : V) (R : ℝ) : ContDiff ℝ ∞ (f.cylinder o R) :=
  (contDiff_const.add ((contDiff_const.add (contDiff_fst.comp contDiff_snd)).smul (f.radial_smooth.comp contDiff_fst))).add
    ((contDiff_snd.comp contDiff_snd).smul contDiff_const)

private theorem scalar_prod_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ → V →L[ℝ] ℝ} {M : ℝ → V →L[ℝ] E} (l : ContDiff ℝ ∞ L) (m : ContDiff ℝ ∞ M) :
    ContDiff ℝ ∞ (fun t => (L t).prod (M t)) := by
  let p : ((V →L[ℝ] ℝ) × (V →L[ℝ] E)) ≃ₗᵢ[ℝ] (V →L[ℝ] ℝ × E) := ContinuousLinearMap.prodₗᵢ ℝ
  exact p.toContinuousLinearEquiv.contDiff.comp (l.prodMk m)

theorem componentMap_smooth (f : TokamakPolarFrame) : ContDiff ℝ ∞ f.componentMap :=
  scalar_prod_smooth (dotCLM.contDiff.comp f.radial_smooth)
    (scalar_prod_smooth (dotCLM.contDiff.comp f.azimuthal_smooth) contDiff_const)

theorem reconstruct_smooth (f : TokamakPolarFrame) : ContDiff ℝ ∞ f.reconstruct :=
  ((((ContinuousLinearMap.smulRightL ℝ Cyl V) (ContinuousLinearMap.fst ℝ ℝ Plane)).contDiff.comp f.radial_smooth).add
    (((ContinuousLinearMap.smulRightL ℝ Cyl V) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ Plane))).contDiff.comp f.azimuthal_smooth)).add contDiff_const

theorem turn_azimuthal (f : TokamakPolarFrame) {b : V} {d : ℝ} (h : b = d • f.n) (t φ : ℝ) :
    tokamakTurn b t (f.azimuthal φ) = f.azimuthal (d*t+φ) := by
  have fixed : tokamakTurn b t f.n = f.n :=
    (tokamakTurn_rigid b t).2.2 _ (by rw [h,LinearMap.map_smul₂,cross_self,smul_zero])
  rw [← f.axial_cross_radial, (tokamakTurn_rigid b t).2.1, fixed,f.turn_radial h,f.axial_cross_radial]

theorem turn_components (f : TokamakPolarFrame) {b : V} {d : ℝ} (h : b = d • f.n) (t φ : ℝ) (v : V) :
    f.componentMap (d*t+φ) (tokamakTurn b t v) = f.componentMap φ v := by
  have fixed : tokamakTurn b t f.n = f.n :=
    (tokamakTurn_rigid b t).2.2 _ (by rw [h,LinearMap.map_smul₂,cross_self,smul_zero])
  have zn := (tokamakTurn_rigid b t).1 f.n v
  rw [fixed] at zn
  rw [componentMap_apply,componentMap_apply,← f.turn_radial h t,← f.turn_azimuthal h t,
    (tokamakTurn_rigid b t).1,(tokamakTurn_rigid b t).1,zn]

theorem frame_matrix (f : TokamakPolarFrame) (φ : ℝ) :
    let E := tokamakFrameMatrix (f.radial φ) (f.azimuthal φ) f.n
    E.transpose * E = 1 ∧ E.det = 1 := by
  intro E
  obtain ⟨rr,tt,nr,nt,rt,orient⟩ := f.frame_vectors φ
  constructor
  · have entry (i j : Fin 3) : (E.transpose * E) i j =
        (![f.radial φ,f.azimuthal φ,f.n] i) ⬝ᵥ (![f.radial φ,f.azimuthal φ,f.n] j) := rfl
    ext i j
    rw [entry]
    fin_cases i <;> fin_cases j <;>
      simp [rr,tt,f.unitN,nr,nt,rt,dotProduct_comm (f.radial φ) f.n,
        dotProduct_comm (f.azimuthal φ) f.n,dotProduct_comm (f.azimuthal φ) (f.radial φ)]
  · change (Matrix.transpose ![f.radial φ,f.azimuthal φ,f.n]).det = 1
    rw [Matrix.det_transpose,← triple_product_eq_det,triple_product_permutation,
      triple_product_permutation,orient,f.unitN]

/-- The radial, azimuthal and vertical components of the actual displacement. -/
def displacement (f : TokamakPolarFrame) (o : V) (R : ℝ) (A : Cyl → V) (q : Cyl) : Cyl :=
  f.componentMap q.1 (A q - f.cylinder o R q)

/-- The moving-frame position formula with the three extracted components is the original
map, pointwise on the whole domain of its definition. -/
theorem frame_map_displacement (f : TokamakPolarFrame) (o : V) (R : ℝ) (A : Cyl → V) :
    tokamakFrameMap R o f.n f.radial f.azimuthal (fun q => (f.displacement o R A q).1)
      (fun q => (f.displacement o R A q).2.1) (fun q => (f.displacement o R A q).2.2) = A := by
  funext q
  calc
    _ = f.cylinder o R q + f.reconstruct q.1 (f.displacement o R A q) := by
      simp only [tokamakFrameMap,cylinder,reconstruct_apply,add_smul]
      abel
    _ = A q := by rw [displacement,reconstruct_componentMap,add_sub_cancel]

#print axioms reconstruct_componentMap
#print axioms componentMap_reconstruct
#print axioms componentMap_smooth
#print axioms reconstruct_smooth
#print axioms cylinder_smooth
#print axioms turn_components
#print axioms frame_matrix
#print axioms frame_map_displacement
end QSR.Target.TokamakPolarFrame
