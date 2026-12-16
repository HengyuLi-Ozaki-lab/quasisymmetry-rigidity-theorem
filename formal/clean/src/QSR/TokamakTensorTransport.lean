import QSR.TokamakRelabel
import QSR.TokamakPullbackRows
import QSR.TokamakFrameDerivative

/-! Transport of the *exact* magnetic one-form and volume through the
label-to-cylinder reparametrization. The two linear coordinate changes may
have either orientation. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.TokamakTaylor QSR.CircleElimination Set Filter Function Matrix
open scoped Topology ContDiff Matrix

def tokamakParameterVector (v : Cyl) : V := ![v.1,v.2.1,v.2.2]

def tokamakColumnMatrix (L : Cyl →L[ℝ] V) : Jet := ![L et,L ex,L ey]ᵀ

def tokamakLabelJac (L : Cyl →L[ℝ] Cyl) : Jet :=
  ![tokamakParameterVector (L et),tokamakParameterVector (L ex),tokamakParameterVector (L ey)]ᵀ

theorem tokamak_column_matrix_apply (L : Cyl →L[ℝ] V) (v : Cyl) :
    (tokamakColumnMatrix L) *ᵥ (tokamakParameterVector v) = L v := by
  have rep : v = v.1 • et + v.2.1 • ex + v.2.2 • ey := by ext <;> simp [et,ex,ey]
  have e := congrArg L rep
  rw [map_add,map_add,map_smul,map_smul,map_smul] at e
  rw [e]
  funext i
  simp [tokamakColumnMatrix,tokamakParameterVector,mulVec,dotProduct,Fin.sum_univ_three,mul_comm]

theorem tokamak_column_matrix_comp (L : Cyl →L[ℝ] V) (M : Cyl →L[ℝ] Cyl) :
    tokamakColumnMatrix (L.comp M) = tokamakColumnMatrix L * tokamakLabelJac M := by
  ext i j
  fin_cases j
  · exact congrFun (tokamak_column_matrix_apply L (M et)).symm i
  · exact congrFun (tokamak_column_matrix_apply L (M ex)).symm i
  · exact congrFun (tokamak_column_matrix_apply L (M ey)).symm i

/-- Exact phase-independent volume and covector in the physical parameter
chart, together with the actual pointwise pushforward of the magnetic speed. -/
theorem tokamak_relabel_volume_covector {E : Cyl → V} {B : Field} {D : Set Plane} {s : ℝ}
    (sn : s ≠ 0) {δ : Plane → ℝ} {P S : Plane → Plane} (b₀ : Plane → Cyl)
    (es : ∀ t, ∀ p ∈ D, DifferentiableAt ℝ E (t,S p))
    (ds : ∀ p ∈ D, ContDiffAt ℝ ∞ S p)
    (dp : ∀ p ∈ D, DifferentiableAt ℝ P (S p))
    (dd : ∀ p ∈ D, ContDiffAt ℝ ∞ δ (S p))
    (left : ∀ p ∈ D, S ∘ P =ᶠ[𝓝 (S p)] id) (right : ∀ p ∈ D, P (S p) = p)
    (volume : ∀ t, ∀ p ∈ D, generatorChartVolume E (t,S p) = generatorChartVolume E (0,S p))
    (form : ∀ t, ∀ p ∈ D, ∀ v : Cyl, B (E (t,S p)) ⬝ᵥ fderiv ℝ E (t,S p) v =
      B (E (0,S p)) ⬝ᵥ fderiv ℝ E (0,S p) v)
    (push : ∀ t, ∀ p ∈ D, fderiv ℝ E (t,S p) (b₀ (S p)) = B (E (t,S p))) :
    let F := E ∘ tokamakToLabels s δ S
    ∀ φ, ∀ p ∈ D, generatorChartVolume F (φ,p) = generatorChartVolume F (0,p) ∧
      (∀ v : Cyl, B (F (φ,p)) ⬝ᵥ fderiv ℝ F (φ,p) v = B (F (0,p)) ⬝ᵥ fderiv ℝ F (0,p) v) ∧
      fderiv ℝ F (φ,p) (tokamakLiftVelocity s δ P S b₀ p) = B (F (φ,p)) := by
  intro F φ p hp
  let C := tokamakToLabels s δ S
  let t := fun ξ : ℝ => (ξ-δ (S p))/s
  have dS := (ds p hp).differentiableAt (by simp)
  have dδ := (dd p hp).differentiableAt (by simp)
  have dc (ξ : ℝ) : DifferentiableAt ℝ C (ξ,p) :=
    (tokamak_toLabels_smooth (q := (ξ,p)) (s := s) (ds p hp) (dd p hp)).differentiableAt (by simp)
  have col (ξ : ℝ) : fderiv ℝ C (ξ,p) = fderiv ℝ C (0,p) := by
    apply ContinuousLinearMap.ext
    intro v
    exact (tokamak_toLabels_fderiv (q := (ξ,p)) (s := s) dS dδ v).trans
      (tokamak_toLabels_fderiv (q := (0,p)) (s := s) dS dδ v).symm
  have chain (ξ : ℝ) : fderiv ℝ F (ξ,p) =
      (fderiv ℝ E (t ξ,S p)).comp (fderiv ℝ C (ξ,p)) :=
    fderiv_comp _ (es _ p hp) (dc ξ)
  have vol (G : Cyl → V) (q : Cyl) :
      generatorChartVolume G q = (tokamakColumnMatrix (fderiv ℝ G q)).det := generatorChartVolume_eq_det G q
  have det (ξ : ℝ) : generatorChartVolume F (ξ,p) =
      generatorChartVolume E (t ξ,S p) * (tokamakLabelJac (fderiv ℝ C (0,p))).det := by
    rw [vol,chain,tokamak_column_matrix_comp,Matrix.det_mul,← vol,col ξ]
  refine ⟨?_,?_,?_⟩
  · rw [det,det,volume _ p hp,volume (t 0) p hp]
  · intro v
    rw [chain,chain,col φ]
    exact (form (t φ) p hp _).trans (form (t 0) p hp _).symm
  · rw [chain,ContinuousLinearMap.comp_apply,tokamak_lift_velocity_push sn b₀ dS (dp p hp)
      dδ (left p hp) (right p hp)]
    exact push (t φ) p hp

/-- Compare two physical phases in their respective rotating orthonormal
frames. Only constancy of the frame determinant is required. -/
theorem tokamak_exact_tensor_comparison {J₁ J₀ O₁ O₀ D N₁ N₀ : Jet} {v h₁ h₀ : V}
    (first : N₁ = O₁ * J₁ * D) (base : N₀ = O₀ * J₀ * D)
    (orth₁ : O₁ᵀ * O₁ = 1) (orth₀ : O₀ᵀ * O₀ = 1) (orient : O₁.det = O₀.det)
    (regular : D.det ≠ 0) (vd : N₁.det = N₀.det)
    (cov : N₁ᵀ *ᵥ h₁ = N₀ᵀ *ᵥ h₀) (push₁ : N₁ *ᵥ v = h₁) (push₀ : N₀ *ᵥ v = h₀) :
    J₁.det = J₀.det ∧ (J₁ᵀ * J₁) *ᵥ (D *ᵥ v) = (J₀ᵀ * J₀) *ᵥ (D *ᵥ v) := by
  have od := Matrix.det_ne_zero_of_left_inverse orth₀
  have ef := vd
  rw [first,base] at ef
  simp only [Matrix.det_mul,orient] at ef
  refine ⟨mul_left_cancel₀ od (mul_right_cancel₀ regular ef),?_⟩
  have cancel : Injective (Dᵀ.mulVec) := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by simpa using regular)))
  apply cancel
  have combine (O J : Jet) (orth : Oᵀ*O=1) :
      (O*J*D)ᵀ * (O*J*D) = Dᵀ * (Jᵀ*J) * D := by
    rw [Matrix.transpose_mul,Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Oᵀ O,orth,Matrix.one_mul]
  rw [← push₁,← push₀,first,base,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,combine _ _ orth₁,combine _ _ orth₀] at cov
  simpa only [Matrix.mulVec_mulVec,Matrix.mul_assoc] using cov

private theorem matrix_eq_columns (F : Cyl → V) (q : Cyl) :
    tokamakChartJacobian F q = tokamakColumnMatrix (fderiv ℝ F q) := by
  ext i j
  fin_cases j <;> rfl

/-- The volume and one-form invariants of the *actual* physical chart give the
two invariance fields required by the six-row induction at every real angle. -/
theorem tokamak_cylinder_invariants_of_frame_factorization {F : Cyl → V} {B : Field} {D : Set Plane}
    {R : ℝ} {r f z : Cyl → ℝ} {O : ℝ → Jet} {v : Plane → Cyl}
    (rho : ∀ p ∈ D, R + p.1 ≠ 0)
    (orth : ∀ φ, (O φ)ᵀ * O φ = 1) (orient : ∀ φ, (O φ).det = (O 0).det)
    (frame : ∀ φ, ∀ p ∈ D, tokamakChartJacobian F (φ,p) =
      O φ * (1 + cylindricalGradient R r f z (φ,p)) * tokamakCylinderDifferential (R+p.1))
    (physical : ∀ φ, ∀ p ∈ D, generatorChartVolume F (φ,p) = generatorChartVolume F (0,p) ∧
      (∀ d : Cyl, B (F (φ,p)) ⬝ᵥ fderiv ℝ F (φ,p) d = B (F (0,p)) ⬝ᵥ fderiv ℝ F (0,p) d) ∧
      fderiv ℝ F (φ,p) (v p) = B (F (φ,p))) :
    AngleIndependent D (cylindricalVolumePullback R r f z) ∧
    ∀ i, AngleIndependent D (fun q => cylindricalCovectorPullback R
      (fun a => (v a.2).2.1) (fun a => (R+a.2.1)*(v a.2).1) (fun a => (v a.2).2.2) r f z q i) := by
  have all (φ : ℝ) (p : Plane) (hp : p ∈ D) := by
    let N := fun t : ℝ => tokamakChartJacobian F (t,p)
    have detN (t : ℝ) : generatorChartVolume F (t,p) = (N t).det := by
      rw [generatorChartVolume_eq_det]; change _ = (tokamakChartJacobian F (t,p)).det
      rw [matrix_eq_columns]; rfl
    have cov : (N φ)ᵀ *ᵥ B (F (φ,p)) = (N 0)ᵀ *ᵥ B (F (0,p)) := by
      funext i
      have applied := (physical φ p hp).2.1 (![et,ex,ey] i)
      exact (dotProduct_comm _ _).trans (applied.trans (dotProduct_comm _ _))
    have push (t : ℝ) : N t *ᵥ tokamakParameterVector (v p) = B (F (t,p)) := by
      rw [show N t = _ from matrix_eq_columns F (t,p),tokamak_column_matrix_apply]
      exact (physical t p hp).2.2
    have detD : (tokamakCylinderDifferential (R+p.1)).det ≠ 0 := by
      have e : (tokamakCylinderDifferential (R+p.1)).det = -(R+p.1) := by
        simp [tokamakCylinderDifferential,Matrix.det_fin_three,add_comm]
      rw [e,neg_ne_zero]
      exact rho p hp
    exact tokamak_exact_tensor_comparison (frame φ p hp) (frame 0 p hp) (orth φ) (orth 0) (orient φ)
      detD ((detN φ).symm.trans ((physical φ p hp).1.trans (detN 0))) cov (push φ) (push 0)
  constructor
  · intro t p hp
    exact (all t p hp).1
  · intro i t p hp
    have ds : tokamakCylinderDifferential (R+p.1) *ᵥ tokamakParameterVector (v p) =
        ![(v p).2.1,(R+p.1)*(v p).1,(v p).2.2] := by
      ext k
      fin_cases k <;> simp [tokamakCylinderDifferential,tokamakParameterVector,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
    have eqn := (all t p hp).2
    rw [ds] at eqn
    exact congrFun eqn i

#print axioms tokamak_cylinder_invariants_of_frame_factorization
#print axioms tokamak_column_matrix_apply
#print axioms tokamak_column_matrix_comp
#print axioms tokamak_relabel_volume_covector
#print axioms tokamak_exact_tensor_comparison
end QSR.Target
