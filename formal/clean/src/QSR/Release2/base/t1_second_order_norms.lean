import QSR.Release2.base.t1_product_assembly
import QSR.TokamakHessianEnergy
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.L2Space

/-! From three true Cartesian energies to the three Fréchet `eLpNorm` layers
used by the product argument. No elliptic or spectral estimate is assumed here. -/
noncomputable section
namespace T1SecondOrderNorms
open QSR.LocalJet QSR.Target QSR.TokamakRellich QSR.TokamakHessianEnergy QSR.TokamakScalarCommutator
open T1ProductAssembly MeasureTheory Filter Set Matrix Finset
open scoped Topology ContDiff ENNReal
open private length_cont from QSR.TokamakRadialPhase
open private partial_germ_zero from QSR.TokamakHessianEnergy

/-- Squared scalar, Euclidean gradient and full ordered Hessian, respectively. -/
def coordinateSquare (j : Fin 3) (u : Scalar) (x : V) : ℝ :=
  ![(u x)^2, grad u x ⬝ᵥ grad u x, ∑ i, ∑ k, (second i k u x)^2] j

private theorem three_squares (a : Fin 3 → ℝ) : (∑ i,a i)^2 ≤ 3*∑ i,(a i)^2 := by
  simpa using (sq_sum_le_card_mul_sum_sq (s:=univ) (f:=a))

private theorem first_norm {u : Scalar} (s : ContDiff ℝ ∞ u) (x : V) :
    ‖iteratedFDeriv ℝ 1 u x‖^2 ≤ 3*∑ i,(cartesianPartial i u x)^2 := by
  have h := derivative_norm_le_coordinate_sum s x 0
  simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by simpa only [sq_abs] using three_squares (fun i => |cartesianPartial i u x|))

private theorem smPartial {u : Scalar} (s : ContDiff ℝ ∞ u) (i : Fin 3) : ContDiff ℝ ∞ (cartesianPartial i u) :=
  (s.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

/-- The sup norm on `Fin 3 → ℝ` costs at most three in the gradient square
and nine in the Hessian square. The same nine works through order two. -/
theorem frechet_square_le_coordinates {u : Scalar} (su : ContDiff ℝ ∞ u) (x : V) (j : Fin 3) :
    ‖iteratedFDeriv ℝ j.val u x‖^2 ≤ 9*coordinateSquare j u x := by
  fin_cases j
  · change ‖iteratedFDeriv ℝ 0 u x‖^2 ≤ 9*(u x)^2
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,sq_abs]; nlinarith only [sq_nonneg (u x)]
  · change ‖iteratedFDeriv ℝ 1 u x‖^2 ≤ 9*(∑ i, cartesianPartial i u x*cartesianPartial i u x)
    simp_rw [← sq]
    linarith only [first_norm su x,show 0≤∑i,(cartesianPartial i u x)^2 from sum_nonneg fun i _ => sq_nonneg _]
  · change ‖iteratedFDeriv ℝ 2 u x‖^2 ≤ 9*∑ i,∑ k,(second i k u x)^2
    have h := pow_le_pow_left₀ (norm_nonneg _) (derivative_norm_le_coordinate_sum su x 1) 2
    have h' := h.trans (three_squares (fun i => ‖iteratedFDeriv ℝ 1 (cartesianPartial i u) x‖))
    have a := sum_le_sum (s:=univ) (fun i _ => first_norm (smPartial su i) x)
    change (∑ i, ‖iteratedFDeriv ℝ 1 (cartesianPartial i u) x‖^2) ≤ ∑ k,3*(∑ i,(second i k u x)^2) at a
    rw [← mul_sum,sum_comm (f:=fun k i => (second i k u x)^2)] at a
    linarith only [h',a]

private theorem coord_zero {u : Scalar} {x : V} (z : u =ᶠ[𝓝 x] 0) (j : Fin 3) : coordinateSquare j u x=0 := by
  have gradz : grad u x=0 := funext fun i => (partial_germ_zero z i).self_of_nhds
  have dz (i k : Fin 3) : second i k u x=0 := (partial_germ_zero (partial_germ_zero z k) i).self_of_nhds
  fin_cases j <;> simp [coordinateSquare,z.self_of_nhds,gradz,dz]

private theorem coord_cont {u : Scalar} (su : ContDiff ℝ ∞ u) (j : Fin 3) : Continuous (coordinateSquare j u) := by
  have gu : ContDiff ℝ ∞ (grad u) := coordGradient.contDiff.comp (su.fderiv_right (by simp))
  fin_cases j
  · exact su.continuous.pow 2
  · exact ((dotCLM.contDiff.comp gu).clm_apply gu).continuous
  · exact continuous_finset_sum univ (fun i _ => continuous_finset_sum univ (fun k _ => ((smPartial (smPartial su k) i).continuous.pow 2)))

/-- A scalar continuous on a compact test support and zero on its complement
is globally continuous and compactly supported, including at the marked point. -/
theorem compact_weighted_test {f u : Scalar} (cu : HasCompactSupport u)
    (near : ∀ x∈tsupport u, ContinuousAt f x) (off : ∀ x∉tsupport u, f x=0) : Continuous f ∧ HasCompactSupport f := by
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x∈tsupport u
    · exact near x hx
    apply continuousAt_const.congr
    filter_upwards [(isClosed_tsupport (f:=u)).isOpen_compl.mem_nhds hx] with y hy using (off y hy).symm
  · apply HasCompactSupport.of_support_subset_isCompact cu
    intro x hx
    by_contra h
    exact hx (off x h)

/-- Exact square-integral interpretation for a genuine real-valued L² function. -/
theorem eLpNorm_two_sqrt {f : Scalar} (hf : MemLp f 2 volume) :
    eLpNorm f 2 volume = ENNReal.ofReal (Real.sqrt (∫ x, (f x)^2)) := by
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hf]
  norm_num [Real.sqrt_eq_rpow,Real.norm_eq_abs,sq_abs,one_div]

/-- Compare actual Bochner squares and extended L² norms in either direction. -/
theorem l2_bound_iff_square {f g : Scalar} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) {C : ℝ} (nn : 0≤C) :
    (eLpNorm f 2 volume ≤ ENNReal.ofReal C*eLpNorm g 2 volume) ↔
      (∫ x, (f x)^2) ≤ C^2*∫ x, (g x)^2 := by
  have pf : 0≤ ∫ x, (f x)^2 := integral_nonneg (fun _ => sq_nonneg _)
  have pg : 0≤ ∫ x, (g x)^2 := integral_nonneg (fun _ => sq_nonneg _)
  rw [eLpNorm_two_sqrt hf,eLpNorm_two_sqrt hg,← ENNReal.ofReal_mul nn,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg nn (Real.sqrt_nonneg _))]
  constructor
  · intro h
    have q := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    simpa only [mul_pow,Real.sq_sqrt pf,Real.sq_sqrt pg] using q
  · intro h
    rw [← Real.sqrt_sq (mul_nonneg nn (Real.sqrt_nonneg _))]
    exact Real.sqrt_le_sqrt (by simpa only [mul_pow,Real.sq_sqrt pg] using h)

/-- A common coordinate-square gain yields the precise second-order statement
used by composition, for any real scalar operator on punctured tests. -/
theorem secondOrderEstimate_of_coordinate_energy_for_test {D : Scalar → Scalar} {o : V} {R τ C : ℝ} {H : ℝ → ℝ}
    (nn : 0≤C) (hc : Continuous H) (hcc : Continuous (deriv (deriv H)))
    {u : Scalar} (test : TokamakPuncturedTest o R u) (j : Fin 3)
    (Dnear : ∀ x∈tsupport u, ContinuousAt (D u) x) (Doff : ∀ x∉tsupport u, D u x=0)
    (energy : (∫ x, (secondWeight o τ H j x)^2*coordinateSquare j u x) ≤
        C^2*∫ x, (Real.exp (H (clock o x))*D u x)^2) :
    eLpNorm (fun y => secondWeight o τ H j y * ‖iteratedFDeriv ℝ j.val u y‖) 2 volume ≤
      ENNReal.ofReal (3*C) * eLpNorm (fun y => Real.exp (H (clock o y)) * D u y) 2 volume := by
  let w := secondWeight o τ H j
  let l := fun x => w x*‖iteratedFDeriv ℝ j.val u x‖
  let q := fun x => (w x)^2*coordinateSquare j u x
  let b := fun x => Real.exp (H (clock o x))*D u x
  have r : Continuous (radius o) := length_cont o
  have t {x : V} (hx : x∈tsupport u) : ContinuousAt (clock o) x := (r.continuousAt.log (test.2.2 hx).1.ne').neg
  have wc {x : V} (hx : x∈tsupport u) : ContinuousAt w x := by
    have pos := (test.2.2 hx).1
    exact (continuousAt_const.mul ((hc.continuousAt.comp (t hx)).rexp.mul
      (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add (hcc.continuousAt.comp (t hx)))))).div
      (r.continuousAt.pow _) (pow_ne_zero _ pos.ne')
  have lc := compact_weighted_test (f:=l) test.2.1 (fun x hx => (wc hx).mul
    ((test.1.continuous_iteratedFDeriv (m:=j.val) (by exact_mod_cast (show (j.val:ℕ∞) ≤ ⊤ from le_top))).norm.continuousAt)) (fun x hx => by
      have h := frechet_square_le_coordinates test.1 x j
      rw [coord_zero (not_mem_tsupport_iff_eventuallyEq.mp hx),mul_zero] at h
      have e : ‖iteratedFDeriv ℝ j.val u x‖ = 0 := by nlinarith only [h,sq_nonneg ‖iteratedFDeriv ℝ j.val u x‖]
      simp [l,e])
  have qc := compact_weighted_test (f:=q) test.2.1 (fun _ hx => ((wc hx).pow 2).mul (coord_cont test.1 j).continuousAt)
    (fun _ hx => by simp [q,coord_zero (not_mem_tsupport_iff_eventuallyEq.mp hx)])
  have bc := compact_weighted_test (f:=b) test.2.1 (fun x hx => ((hc.continuousAt.comp (t hx)).rexp).mul (Dnear x hx))
    (fun x hx => by simp [b,Doff x hx])
  apply (l2_bound_iff_square (lc.1.memLp_of_hasCompactSupport lc.2) (bc.1.memLp_of_hasCompactSupport bc.2) (by positivity : 0≤3*C)).mpr
  have qi : Integrable q := qc.1.integrable_of_hasCompactSupport qc.2
  have point (x : V) : (l x)^2 ≤ 9*q x := by
    dsimp only [l,q]; rw [mul_pow]; calc
      _ ≤ (w x)^2*(9*coordinateSquare j u x) := mul_le_mul_of_nonneg_left (frechet_square_le_coordinates test.1 x j) (sq_nonneg _)
      _ = _ := by ring
  have h := integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg (l x)) (qi.const_mul 9) (ae_of_all _ point)
  change (∫ x,(l x)^2) ≤ ∫ x,9*q x at h
  rw [integral_const_mul] at h
  have e : (∫ x,q x) ≤ C^2*∫ x,(b x)^2 := energy
  change (∫ x,(l x)^2) ≤ (3*C)^2*∫ x,(b x)^2
  linarith only [h,e]

theorem secondOrderEstimate_of_coordinate_energy {D : Scalar → Scalar} {o : V} {R τ C : ℝ} {H : ℝ → ℝ}
    (nn : 0≤C) (hc : Continuous H) (hcc : Continuous (deriv (deriv H)))
    (Dnear : ∀ u : Scalar, TokamakPuncturedTest o R u → ∀ x∈tsupport u, ContinuousAt (D u) x)
    (Doff : ∀ u : Scalar, TokamakPuncturedTest o R u → ∀ x∉tsupport u, D u x=0)
    (energy : ∀ u : Scalar, TokamakPuncturedTest o R u → ∀ j : Fin 3,
      (∫ x, (secondWeight o τ H j x)^2*coordinateSquare j u x) ≤
        C^2*∫ x, (Real.exp (H (clock o x))*D u x)^2) : SecondOrderEstimate D o R τ (3*C) H := by
  intro u test j
  exact secondOrderEstimate_of_coordinate_energy_for_test nn hc hcc test j (Dnear u test) (Doff u test) (energy u test j)

#print axioms secondOrderEstimate_of_coordinate_energy_for_test
#print axioms frechet_square_le_coordinates
#print axioms eLpNorm_two_sqrt
#print axioms l2_bound_iff_square
#print axioms secondOrderEstimate_of_coordinate_energy
end T1SecondOrderNorms
