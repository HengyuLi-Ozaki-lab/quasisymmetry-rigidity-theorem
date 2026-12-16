import QSR.TokamakMixedJet
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Extract actual spatial partial derivatives of transverse Taylor polynomials.
Smoothness is used only on the open physical chart around the axis mark. -/
noncomputable section
namespace QSR.TokamakTaylor
open Set Function
open QSR.CircleElimination
open scoped Topology ContDiff

private theorem coefficient_y (f : Cyl → ℝ) (φ : ℝ) (i k : ℕ) :
    coefficient f φ i (k+1) * ((k+1 : ℕ) : ℝ) = coefficient (dir ey f) φ i k := by
  simp only [coefficient, iterate_succ_apply, Nat.factorial_succ, Nat.cast_mul]
  field_simp
  ring

private theorem coefficient_x {U : Set Cyl} (hu : IsOpen U) {f : Cyl → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) {φ : ℝ} (hm : (φ,(0,0)) ∈ U) (i k : ℕ) :
    coefficient f φ (i+1) k * ((i+1 : ℕ) : ℝ) = coefficient (dir ex f) φ i k := by
  have move := iter_dir_congr hu (iter_dir_comm hu hf ey ex k) ex i hm
  simp only [coefficient, iterate_succ_apply, Nat.factorial_succ, Nat.cast_mul, move]
  field_simp
  ring

/-- Differentiating the degree-(j+1) Taylor layer in Y extracts the degree-j
layer of the Y derivative, without requiring an interchange of directions. -/
theorem dy_transverseTerm_succ (j : ℕ) (f : Cyl → ℝ) (φ : ℝ) (p : Plane) :
    dy (transverseTerm (j+1) f φ) p = transverseTerm j (dir ey f) φ p := by
  obtain ⟨x,y⟩ := p
  let n := j+1
  let c := fun i => coefficient f φ i (n-i)*x^i
  have hsum : HasDerivAt (fun v => ∑ i ∈ Finset.range (n+1), c i * v^(n-i))
      (∑ i ∈ Finset.range (n+1), c i * (((n-i : ℕ) : ℝ)*y^(n-i-1))) y :=
    HasDerivAt.sum fun i _ => (hasDerivAt_pow (n-i) y).const_mul (c i)
  have chain := ((transverseTerm_differentiable n f φ (x,y)).hasFDerivAt).comp_hasDerivAt
    (f := fun t : ℝ => (x,t)) y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  change HasDerivAt (fun v => ∑ i ∈ Finset.range (n+1), c i*v^(n-i))
    (dy (transverseTerm n f φ) (x,y)) y at chain
  rw [chain.unique hsum, Finset.sum_range_succ]
  simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
  unfold transverseTerm
  apply Finset.sum_congr rfl
  intro i hi
  have le : i ≤ j := by have := Finset.mem_range.mp hi; dsimp [n] at this; omega
  have gap : n-i = (j-i)+1 := by dsimp [n]; omega
  simp only [c, gap, Nat.add_sub_cancel]
  rw [← coefficient_y f φ i (j-i)]
  ring

/-- The X derivative may be commuted past the Y derivatives at a smooth mark. -/
theorem dx_transverseTerm_succ {U : Set Cyl} (hu : IsOpen U) {f : Cyl → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (j : ℕ) {φ : ℝ} (hm : (φ,(0,0)) ∈ U) (p : Plane) :
    dx (transverseTerm (j+1) f φ) p = transverseTerm j (dir ex f) φ p := by
  obtain ⟨x,y⟩ := p
  let n := j+1
  let c := fun i => coefficient f φ i (n-i)
  have hsum : HasDerivAt (fun v => ∑ i ∈ Finset.range (n+1), c i*v^i*y^(n-i))
      (∑ i ∈ Finset.range (n+1), c i*((i : ℝ)*x^(i-1))*y^(n-i)) x :=
    HasDerivAt.sum fun i _ => ((hasDerivAt_pow i x).const_mul (c i)).mul_const _
  have chain := ((transverseTerm_differentiable n f φ (x,y)).hasFDerivAt).comp_hasDerivAt
    (f := fun t : ℝ => (t,y)) x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  change HasDerivAt (fun v => ∑ i ∈ Finset.range (n+1), c i*v^i*y^(n-i))
    (dx (transverseTerm n f φ) (x,y)) x at chain
  rw [chain.unique hsum, Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  unfold transverseTerm
  apply Finset.sum_congr rfl
  intro i _
  have gap : n-(i+1) = j-i := by dsimp [n]; omega
  simp only [c, gap, Nat.add_sub_cancel]
  rw [← coefficient_x hu hf hm i (j-i)]
  ring

/-- Angular differentiation preserves the transverse degree. -/
theorem dangle_transverseTerm {U : Set Cyl} (hu : IsOpen U) {f : Cyl → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (j : ℕ) {φ : ℝ} (hm : (φ,(0,0)) ∈ U) (p : Plane) :
    dangle (transverseTerm j f) φ p = transverseTerm j (dir et f) φ p := by
  apply HasDerivAt.deriv
  apply HasDerivAt.sum
  intro i _
  apply HasDerivAt.mul_const
  apply HasDerivAt.mul_const
  let g := (dir ex)^[i] ((dir ey)^[j-i] f)
  have hg := smooth_iter hu (smooth_iter hu hf ey (j-i)) ex i
  have hgq := hg.contDiffAt (hu.mem_nhds hm)
  have h : HasDerivAt (fun θ : ℝ => g (θ,(0,0))) (dir et g (φ,(0,0))) φ :=
    (hgq.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (f := fun θ : ℝ => (θ,(0,0))) φ ((hasDerivAt_id φ).prodMk (hasDerivAt_const φ ((0,0) : Plane)))
  have move := (iter_dir_congr hu (iter_dir_comm hu hf ey et (j-i)) ex i).trans
    (iter_dir_comm hu (smooth_iter hu hf ey (j-i)) ex et i)
  simpa only [coefficient, move hm] using (h.div_const (i.factorial : ℝ)).div_const ((j-i).factorial : ℝ)

#print axioms dy_transverseTerm_succ
#print axioms dx_transverseTerm_succ
#print axioms dangle_transverseTerm
end QSR.TokamakTaylor
