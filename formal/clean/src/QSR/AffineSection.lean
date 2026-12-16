import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace QSR.AffineSection
open Matrix Set
noncomputable section

abbrev M := Matrix (Fin 2) (Fin 2) ℝ
abbrev V := Fin 2 → ℝ

/-- The first coordinate is the chosen testing direction. -/
theorem offdiag_sign {G H : M} (hg : G.IsSymm) (hh : H.IsSymm)
    (ht : G.trace = H.trace) (hd : G.det = H.det) (he : G 0 0 = H 0 0) :
    G 1 1 = H 1 1 ∧ (G 0 1 = H 0 1 ∨ G 0 1 = -H 0 1) := by
  have ht' := ht
  rw [trace_fin_two, trace_fin_two, he] at ht'
  have hc := add_left_cancel ht'
  rw [det_fin_two, det_fin_two, hg.apply 0 1, hh.apply 0 1, he, hc] at hd
  refine ⟨hc, ?_⟩
  have hprod : (G 0 1 - H 0 1) * (G 0 1 + H 0 1) = 0 := by nlinarith [hd]
  rcases mul_eq_zero.mp hprod with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

private theorem curve_constant_e1 {X : Type*} [TopologicalSpace X] {s : Set X} {G : X → M}
    (hs : IsPreconnected s) (hcont : ContinuousOn G s) (hsym : ∀ x ∈ s, (G x).IsSymm)
    {t d a : ℝ} (ht : ∀ x ∈ s, (G x).trace = t) (hd : ∀ x ∈ s, (G x).det = d)
    (ha : ∀ x ∈ s, G x 0 0 = a) {x y : X} (hx : x ∈ s) (hy : y ∈ s) : G x = G y := by
  have hpair {z : X} (hz : z ∈ s) := offdiag_sign (hsym z hz) (hsym x hx)
    ((ht z hz).trans (ht x hx).symm) ((hd z hz).trans (hd x hx).symm)
    ((ha z hz).trans (ha x hx).symm)
  have hm : MapsTo (fun z => G z 0 1) s {G x 0 1, -(G x 0 1)} :=
    fun z hz => (hpair hz).2
  have h01 := hs.constant_of_mapsTo ((continuous_apply_apply 0 1).comp_continuousOn hcont) hm hx hy
  ext i j
  fin_cases i <;> fin_cases j
  · exact (ha _ hx).trans (ha _ hy).symm
  · exact h01
  · exact ((hsym x hx).apply 0 1).trans (h01.trans ((hsym y hy).apply 0 1).symm)
  · exact (hpair hy).1.symm

/-- Columns are v and its quarter-turn. Their common length need not be one. -/
private def frame (v : V) : M := !![v 0, -v 1; v 1, v 0]
private def compression (v : V) (G : M) : M := (frame v)ᵀ * G * frame v

private theorem compression_trace (v : V) (G : M) :
    (compression v G).trace = (v ⬝ᵥ v) * G.trace := by
  simp [compression, frame, trace_fin_two, Matrix.mul_apply, dotProduct, Fin.sum_univ_two]
  ring

private theorem compression_apply (v : V) (G : M) :
    compression v G 0 0 = v ⬝ᵥ (G *ᵥ v) := by
  simp [compression, frame, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- A symmetric matrix-valued continuous function on any preconnected parameter
set is constant if its trace, determinant and quadratic form on one fixed
nonzero real direction are constant. -/
theorem curve_constant {X : Type*} [TopologicalSpace X] {s : Set X} {G : X → M} (v : V)
    (hv : v ≠ 0) (hs : IsPreconnected s) (hcont : ContinuousOn G s)
    (hsym : ∀ x ∈ s, (G x).IsSymm) {t d a : ℝ}
    (ht : ∀ x ∈ s, (G x).trace = t) (hd : ∀ x ∈ s, (G x).det = d)
    (ha : ∀ x ∈ s, v ⬝ᵥ (G x *ᵥ v) = a) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    G x = G y := by
  have hsym' (z : X) (hz : z ∈ s) : (compression v (G z)).IsSymm := by
    unfold compression Matrix.IsSymm
    rw [transpose_mul, transpose_mul, transpose_transpose, (hsym z hz).eq, Matrix.mul_assoc]
  have hc : ContinuousOn (fun z => compression v (G z)) s :=
    (continuousOn_const.mul hcont).mul continuousOn_const
  have h := curve_constant_e1 (t := (v ⬝ᵥ v) * t) (d := (frame v).det * d * (frame v).det)
    (a := a) hs hc hsym'
    (fun z hz => (compression_trace v (G z)).trans (by rw [ht z hz]))
    (fun z hz => by simp only [compression, Matrix.det_mul, Matrix.det_transpose, hd z hz])
    (fun z hz => (compression_apply v (G z)).trans (ha z hz)) hx hy
  have hdet : (frame v).det ≠ 0 := by
    have hpos : v ⬝ᵥ v ≠ 0 := dotProduct_self_eq_zero.not.mpr hv
    simpa [frame, Matrix.det_fin_two_of, dotProduct, Fin.sum_univ_two] using hpos
  have hu := (Matrix.isUnit_iff_isUnit_det (frame v)).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hut := (Matrix.isUnit_iff_isUnit_det (frame v)ᵀ).mpr
    (by simpa using isUnit_iff_ne_zero.mpr hdet)
  exact hut.mul_left_cancel (hu.mul_right_cancel h)

/-- The two positive inequalities are Sylvester's criterion for a real
symmetric 2-by-2 matrix. The derivative D of a symmetric curve is symmetric. -/
theorem nonsingular_tangent {G D : M} (hg : G.IsSymm) (hs : D.IsSymm)
    (ha : 0 < G 0 0) (hdet : 0 < G.det) (hne : D ≠ 0) (ht : (G⁻¹ * D).trace = 0) :
    IsUnit D := by
  have hh := ht
  rw [Matrix.inv_def, Matrix.smul_mul, Matrix.trace_smul, Ring.inverse_eq_inv,
    smul_eq_mul] at hh
  have hnum := (mul_eq_zero.mp hh).resolve_left (inv_ne_zero hdet.ne')
  simp [trace_fin_two, adjugate_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    hg.apply 0 1, hs.apply 0 1] at hnum
  rw [det_fin_two, hg.apply 0 1] at hdet
  apply (Matrix.isUnit_iff_isUnit_det D).mpr
  apply isUnit_iff_ne_zero.mpr
  intro hd
  rw [det_fin_two, hs.apply 0 1] at hd
  have hsq : (G 0 0 * D 0 1 - G 0 1 * D 0 0)^2 +
      (G 0 0 * G 1 1 - G 0 1 * G 0 1) * (D 0 0)^2 = 0 := by
    linear_combination G 0 0 * D 0 0 * hnum - (G 0 0)^2 * hd
  have hx : D 0 0 = 0 := by
    by_cases hz : D 0 0 = 0
    · exact hz
    · have hp := mul_pos hdet (sq_pos_of_ne_zero hz)
      nlinarith only [hsq, hp, sq_nonneg (G 0 0 * D 0 1 - G 0 1 * D 0 0)]
  have hy : D 0 1 = 0 := by
    rw [hx] at hd
    nlinarith
  have hz : D 1 1 = 0 := by
    rw [hx, hy] at hnum
    simpa [ha.ne'] using hnum
  apply hne
  ext i j
  fin_cases i <;> fin_cases j
  · exact hx
  · exact hy
  · exact (hs.apply 0 1).trans hy
  · exact hz

#print axioms offdiag_sign
#print axioms curve_constant
#print axioms nonsingular_tangent

end
end QSR.AffineSection
