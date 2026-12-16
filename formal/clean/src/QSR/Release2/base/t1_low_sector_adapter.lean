import QSR.Release2.base.t1_low_perturbation
import QSR.Release2.base.t1_two_sector_gluing
import QSR.Release2.base.t1_flat_model_estimate

/-! The low-curvature perturbation and the norm conversion use the same raw
test, phase and physical coefficient. Here the raw frequency N is constant τ. -/
noncomputable section
namespace T1LowSectorAdapter
open QSR.LocalJet QSR.Target QSR.TokamakRellich QSR.TokamakHessianEnergy QSR.TokamakScalarCommutator
open T1LowPerturbation T1ProductAssembly T1SecondOrderNorms T1TwoSectorGluing
open Set MeasureTheory Filter Finset Matrix
open scoped ContDiff Topology ENNReal
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open private coord_zero from QSR.Release2.base.t1_second_order_norms
open private partial_germ_zero smooth_d from QSR.TokamakHessianEnergy
open private physical_matrix sum_cont from QSR.Release2.base.t1_low_perturbation
open private length_shift from QSR.TokamakOuterResidual

def layerIntegral (a L τ : ℝ) (o : V) (u : Scalar) (j : Fin 3) : ℝ :=
  ∫ x, (secondWeight o τ (logProfile L (a*L)) j x)^2*coordinateSquare j u x

/-- Exact equality of the three original-coordinate layer integrals, with
the same signed function and physical volume on both sides. -/
theorem raw_energy_eq_layers {a L τ R : ℝ} {o : V} {u : Scalar} (test : TokamakPuncturedTest o R u) :
    rawThreeEnergy a L o (fun _=>τ) (fun x=>logProfile L (a*L) (clock o x)) u =
      layerIntegral a L τ o u 0 + layerIntegral a L τ o u 1 + layerIntegral a L τ o u 2 := by
  unfold rawThreeEnergy layerIntegral
  apply congrArg₂ (·+·)
  · apply congrArg₂ (·+·)
    · apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      by_cases hx : x∈tsupport u
      · have hr := (test.2.2 hx).1
        simp only [secondWeight,stage,Fin.val_zero,Nat.sub_zero,Matrix.cons_val_zero,coordinateSquare,
          (log_profile_derivatives L (a*L)).2.2,clock,neg_neg,Real.exp_log hr,radius]
        ring
      · have z := (not_mem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds
        simp [coordinateSquare,z]
    · apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      by_cases hx : x∈tsupport u
      · have hr := (test.2.2 hx).1
        change (∑ i, _)=_^2 * (grad u x ⬝ᵥ grad u x)
        simp only [secondWeight,show stage τ 1=1 from rfl,Fin.val_one,Nat.reduceSub,Matrix.cons_val_one,Matrix.head_cons,pow_one,
          (log_profile_derivatives L (a*L)).2.2,clock,neg_neg,radius,Real.exp_log hr]
        simp only [dotProduct,grad,coordGradient,Fin.sum_univ_three,cartesianPartial]
        ring
      · have z := not_mem_tsupport_iff_eventuallyEq.mp hx
        have dz (i : Fin 3) := (partial_germ_zero z i).self_of_nhds
        simp [dz,coord_zero z]
  · apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x∈tsupport u
    · have hr := (test.2.2 hx).1
      change (∑ i, ∑ j, _) = _^2*(∑ i, ∑ j, (second i j u x)^2)
      simp only [secondWeight,show stage τ 2=τ⁻¹ from rfl,Fin.reduceFinMk,Fin.val_two,Nat.sub_self,pow_zero,div_one,
        Matrix.cons_val_two,Matrix.cons_val_one,Matrix.cons_val_zero,Matrix.head_cons,
        (log_profile_derivatives L (a*L)).2.2,clock,neg_neg,radius,Real.exp_log hr,mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    · have z := not_mem_tsupport_iff_eventuallyEq.mp hx
      have dz (i j : Fin 3) := (partial_germ_zero (partial_germ_zero z j) i).self_of_nhds
      simp [hessianLayer,dz,coord_zero z]

private theorem layer_nonnegative (a L τ : ℝ) (o : V) (u : Scalar) (j : Fin 3) :
    0≤layerIntegral a L τ o u j := by
  apply integral_nonneg
  intro x
  apply mul_nonneg (sq_nonneg _)
  fin_cases j
  · exact sq_nonneg _
  · change 0≤∑ i,cartesianPartial i u x*cartesianPartial i u x
    exact Finset.sum_nonneg fun i _=>mul_self_nonneg _
  · change 0≤∑ i,∑ j,(second i j u x)^2
    exact Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>sq_nonneg _

/-- A squared flat coordinate-layer bound C² on the very same ball gives the
physical low-sector three-layer estimate with eLpNorm constant 12 C.
The required perturbation budget uses the sum of three flat energies. -/
theorem low_sector_of_flat_coordinates {B : Field} {p α : Scalar} {o : V} {a L τ M Q C R : ℝ}
    (ap : 0<a) (tp : 0<τ) (tl : τ≤L) (cn : 0≤C)
    (budget : 36*(3*C^2)*(M/a*Real.sqrt Q)^2≤1)
    (matrix : ∀ x, radius o x<R → let A := tokamakPrincipalMatrix B p α
      ContinuousAt A x ∧ MatrixControl (A x) (fderiv ℝ A x) (M*radius o x) M)
    (flat : ∀ u, TokamakPuncturedTest o R u → ∀ j,
      layerIntegral a L τ o u j ≤ C^2*∫ x, (Real.exp (logProfile L (a*L) (clock o x))*tokamakLaplacian u x)^2) :
    SectorEstimate (tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α)) o R τ (12*C)
      (logProfile L (a*L)) {x | (a*L)*radius o x ≤ Q} := by
  intro u test sector j
  let H := logProfile L (a*L)
  let φ := fun x => H (clock o x)
  have smooth := (log_profile_derivatives L (a*L)).1
  have pcont (x : V) (hx : x∈tsupport u) : ContinuousAt φ x :=
    smooth.continuous.continuousAt.comp (((length_shift o).continuousAt.log ((test.2.2 hx).1.ne')).neg)
  have fbound := fun j => flat u test j
  have fe : rawThreeEnergy a L o (fun _=>τ) φ u ≤
      (3*C^2)*(∫ x, (Real.exp (φ x)*tokamakLaplacian u x)^2) := by
    rw [raw_energy_eq_layers test]
    exact (add_le_add (add_le_add (fbound 0) (fbound 1)) (fbound 2)).trans_eq (by dsimp only [φ,H]; ring)
  have de := low_three_layer_absorption test.2.1 test.1 ap (tp.trans_le tl).le
    (by positivity) budget (φ := φ) (N := fun _ =>τ) (fun x hx => ⟨tp,tl,sector hx,continuousAt_const,
      pcont x hx,matrix x (test.2.2 hx).2⟩) fe
  rw [raw_energy_eq_layers test] at de
  have un := layer_nonnegative a L τ o u
  have single : layerIntegral a L τ o u j ≤ layerIntegral a L τ o u 0+layerIntegral a L τ o u 1+
      layerIntegral a L τ o u 2 := by
    simpa only [Fin.sum_univ_three] using Finset.single_le_sum (f := layerIntegral a L τ o u) (fun i _=>un i) (Finset.mem_univ j)
  have action (x : V) : physicalPrincipal B p α u x=∑ i, ∑ j, tokamakPrincipalMatrix B p α x i j*second i j u x :=
    physical_matrix B p α test.1 x
  have reg (x : V) (hx : x∈tsupport u) : ContinuousAt (physicalPrincipal B p α u) x := by
    rw [show physicalPrincipal B p α u = _ from funext action]
    apply sum_cont
    intro i
    apply sum_cont
    intro j
    have m := (matrix x (test.2.2 hx).2).1
    exact ((continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp m)).mul
      ((smooth_d (smooth_d test.1 j) i).continuous.continuousAt)
  have off (x : V) (hx : x∉tsupport u) : physicalPrincipal B p α u x=0 := by
    have z := not_mem_tsupport_iff_eventuallyEq.mp hx
    have dz (i j : Fin 3) : second i j u x=0 := (partial_germ_zero (partial_germ_zero z j) i).self_of_nhds
    simp [action,dz]
  have h2 := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp smooth).2).2.continuous
  rw [show 12*C=3*(4*C) by ring]
  apply secondOrderEstimate_of_coordinate_energy_for_test (D := physicalPrincipal B p α)
    (mul_nonneg (by norm_num) cn) smooth.continuous h2 test j reg off
  apply (single.trans de).trans
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => sq_nonneg _)
  nlinarith [sq_nonneg C]

/-- For all integer model parameters n≥3 the low-region bound is unconditional
on every indicated physical matrix patch.  Its norm constant 67200 is uniform
in the radius, center, perturbation size and curvature cutoff Q. -/
theorem low_sector_estimate {B : Field} {p α : Scalar} {o : V} {a M Q R : ℝ} {n : ℕ}
    (num : 3≤n) (ap : 0<a) (rp : 0<R)
    (cap : (a*((n:ℝ)+1/4))*R≤(n:ℝ)/4)
    (budget : 36*(3*(5600:ℝ)^2)*(M/a*Real.sqrt Q)^2≤1)
    (matrix : ∀ x, radius o x<R → let A := tokamakPrincipalMatrix B p α
      ContinuousAt A x ∧ MatrixControl (A x) (fderiv ℝ A x) (M*radius o x) M) :
    let L := (n:ℝ)+1/4
    SectorEstimate (tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α)) o R n 67200
      (logProfile L (a*L)) {x | (a*L)*radius o x ≤ Q} := by
  intro L
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have lp : 0<L := by dsimp only [L]; linarith
  rw [show (67200:ℝ)=12*5600 by norm_num]
  apply low_sector_of_flat_coordinates ap np (by dsimp [L]; linarith) (by norm_num) budget matrix
  intro u test j
  exact T1FlatModelEstimate.unshifted_coordinate_energy num (mul_nonneg ap.le lp.le) rp cap
    (by linarith) (by linarith) test j

#print axioms raw_energy_eq_layers
#print axioms low_sector_of_flat_coordinates
#print axioms low_sector_estimate
end T1LowSectorAdapter
