import QSR.CircleElimination
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section
namespace QSR.CircleElimination
open Matrix

/-- A real normal-plane linearization conjugate to a nonzero multiple of the
quarter turn has the two matrix invariants required by `transverse_flatness`.
The change of basis may have either orientation. -/
theorem normal_matrix_of_conjugate_quarter_turn {C L : M} {a : ℝ}
    (hC : C.det ≠ 0) (ha : a ≠ 0)
    (linearization : L = C * (a • (!![0, -1; 1, 0] : M)) * C⁻¹) :
    L.trace = 0 ∧ 0 < L.det := by
  let J : M := !![0, -1; 1, 0]
  have invertible : IsUnit C.det := isUnit_iff_ne_zero.mpr hC
  have traceJ : J.trace = 0 := by norm_num [J, Matrix.trace_fin_two_of]
  have detJ : J.det = 1 := by norm_num [J, Matrix.det_fin_two_of]
  change L = C * (a • J) * C⁻¹ at linearization
  rw [linearization]
  constructor
  · rw [Matrix.trace_mul_cycle, C.nonsing_inv_mul invertible, one_mul, Matrix.trace_smul, traceJ,
      smul_zero]
  · calc
      0 < a ^ 2 := sq_pos_of_ne_zero ha
      _ = (a • J).det := by simp [Matrix.det_smul, detJ]
      _ = (C * (a • J) * C⁻¹).det := by
        rw [Matrix.det_mul, Matrix.det_mul]
        have cancel := C.det_nonsing_inv_mul_det invertible
        calc
          (a • J).det = (C⁻¹.det * C.det) * (a • J).det := by rw [cancel, one_mul]
          _ = _ := by ring

#print axioms normal_matrix_of_conjugate_quarter_turn
end QSR.CircleElimination
