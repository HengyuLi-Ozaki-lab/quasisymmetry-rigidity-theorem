import QSR.TokamakPullbackRemainder
import QSR.Local

/-! Cartesian derivatives of the physical moving-frame chart. -/
noncomputable section
namespace QSR.TokamakTaylor
open QSR.LocalJet Filter Matrix
open scoped Topology

/-- Physical position in the radial, tangential and vertical frame. -/
def tokamakFrameMap (R : ℝ) (o n : V) (eR eT : ℝ → V) (r f z : Cyl → ℝ) (q : Cyl) : V :=
  o + (R + q.2.1 + r q) • eR q.1 + f q • eT q.1 + (q.2.2 + z q) • n

/-- Rows are fixed Cartesian components; columns are ∂φ, ∂X, ∂Y. -/
def tokamakChartJacobian (F : Cyl → V) (q : Cyl) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => fderiv ℝ F q (![et,ex,ey] j) i

/-- Put the radial, tangential and vertical frame vectors in the columns. -/
def tokamakFrameMatrix (eR eT n : V) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (![eR,eT,n] j) i

/-- Coordinate columns ∂φ, ∂X, ∂Y in physical components eR, eT, n. -/
def tokamakCylinderDifferential (d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0,1,0; d,0,0; 0,0,1]

/-- Differentiate the physical chart itself, including both rotating frame terms. -/
theorem tokamak_frame_map_derivative (R : ℝ) (o n : V) {eR eT : ℝ → V} {r f z : Cyl → ℝ} {q : Cyl}
    (rad : HasDerivAt eR (eT q.1) q.1) (tan : HasDerivAt eT (-eR q.1) q.1)
    (dr : DifferentiableAt ℝ r q) (df : DifferentiableAt ℝ f q) (dz : DifferentiableAt ℝ z q)
    (d : Cyl) :
    fderiv ℝ (tokamakFrameMap R o n eR eT r f z) q d =
      (d.2.1 + dir d r q - f q * d.1) • eR q.1 +
      (dir d f q + (R + q.2.1 + r q) * d.1) • eT q.1 + (d.2.2 + dir d z q) • n := by
  have dx := hasFDerivAt_fst (𝕜 := ℝ) (p := q.2) |>.comp q hasFDerivAt_snd
  have dy := hasFDerivAt_snd (𝕜 := ℝ) (p := q.2) |>.comp q hasFDerivAt_snd
  have hrad := rad.hasFDerivAt.comp q hasFDerivAt_fst
  have htan := tan.hasFDerivAt.comp q hasFDerivAt_fst
  have val := (((dx.const_add R).add dr.hasFDerivAt).smul hrad).const_add o
  have der := (val.add (df.hasFDerivAt.smul htan)).add ((dy.add dz.hasFDerivAt).smul_const n)
  change fderiv ℝ _ q d = _
  rw [show fderiv ℝ (tokamakFrameMap R o n eR eT r f z) q = _ from der.fderiv]
  ext i
  simp [dir,ContinuousLinearMap.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- The angular column contains the frame connection, the radial and height
columns include the derivatives of the two coordinate offsets. -/
theorem tokamak_frame_map_columns (R : ℝ) (o n : V) {eR eT : ℝ → V} {r f z : Cyl → ℝ} {q : Cyl}
    (rad : HasDerivAt eR (eT q.1) q.1) (tan : HasDerivAt eT (-eR q.1) q.1)
    (dr : DifferentiableAt ℝ r q) (df : DifferentiableAt ℝ f q) (dz : DifferentiableAt ℝ z q) :
    let F := tokamakFrameMap R o n eR eT r f z
    fderiv ℝ F q et = (dir et r q-f q) • eR q.1 +
      (dir et f q + (R+q.2.1+r q)) • eT q.1 + dir et z q • n ∧
    fderiv ℝ F q ex = (1+dir ex r q) • eR q.1 + dir ex f q • eT q.1 + dir ex z q • n ∧
    fderiv ℝ F q ey = dir ey r q • eR q.1 + dir ey f q • eT q.1 + (1+dir ey z q) • n := by
  let col := tokamak_frame_map_derivative R o n rad tan dr df dz
  exact ⟨by simpa [et] using col et,by simpa [ex] using col ex,by simpa [ey] using col ey⟩

/-- The Cartesian Jacobian of an actual chart agreeing locally with the
physical expression. In particular F can be the physical map E composed with
its genuine coordinate change C. -/
theorem tokamak_chart_jacobian_of_frame_germ (R : ℝ) (o n : V) {eR eT : ℝ → V}
    {r f z : Cyl → ℝ} {F : Cyl → V} {q : Cyl}
    (germ : F =ᶠ[𝓝 q] tokamakFrameMap R o n eR eT r f z)
    (rad : HasDerivAt eR (eT q.1) q.1) (tan : HasDerivAt eT (-eR q.1) q.1)
    (dr : DifferentiableAt ℝ r q) (df : DifferentiableAt ℝ f q) (dz : DifferentiableAt ℝ z q)
    (radius : R+q.2.1 ≠ 0) :
    tokamakChartJacobian F q = tokamakFrameMatrix (eR q.1) (eT q.1) n *
      (1 + cylindricalGradient R r f z q) * tokamakCylinderDifferential (R+q.2.1) := by
  obtain ⟨ang,radial,height⟩ := tokamak_frame_map_columns R o n rad tan dr df dz
  ext i j
  fin_cases j <;> simp [tokamakChartJacobian,germ.fderiv_eq,ang,radial,height,tokamakFrameMatrix,
    tokamakCylinderDifferential,cylindricalGradient,inverseRadius,Matrix.mul_apply,Fin.sum_univ_three,
    Matrix.one_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  all_goals
    try field_simp [radius]
    ring

#print axioms tokamak_frame_map_derivative
#print axioms tokamak_frame_map_columns
#print axioms tokamak_chart_jacobian_of_frame_germ
end QSR.TokamakTaylor
