import QSR.Target
import Mathlib.LinearAlgebra.Matrix.DotProduct

noncomputable section
namespace QSR.AxisHessian
open QSR.LocalJet QSR.Target Matrix Filter
open scoped Topology

/-- Sum the three normal quadratic measurements in the fixed ambient frame. -/
private theorem cross_sum (d : Jet) (t : V) :
    ∑ i, (((t ×₃ basisVec i) ᵥ* d) ⬝ᵥ (t ×₃ basisVec i)) =
      (t ⬝ᵥ t) * d.trace - ((t ᵥ* d) ⬝ᵥ t) := by
  simp [dotProduct, Matrix.vecMul, Matrix.trace, Matrix.diag, Fin.sum_univ_three,
    basisVec, Pi.single_apply, cross_apply]
  ring

private theorem exists_nonzero_normal {t : V} (ht : t ≠ 0) :
    ∃ i : Fin 3, t ×₃ basisVec i ≠ 0 := by
  by_contra! hall
  have h0 := congrFun (hall 1) 2
  have h1 := congrFun (hall 0) 2
  have h2 := congrFun (hall 0) 1
  simp [basisVec, Pi.single_apply, cross_apply] at h0 h1 h2
  apply ht
  funext i
  fin_cases i <;> simp [h0, h1, h2]

/-- A tangent in the kernel and definiteness on its normal plane force
the ambient Hessian trace to be nonzero. -/
theorem normal_hessian_trace_ne {χ : V → ℝ} {x t : V} (ht : t ≠ 0)
    (hker : fderiv ℝ (grad χ) x t = 0) (hdef : NormalDefinite χ x t) :
    (fieldJet (grad χ) x).trace ≠ 0 := by
  let n : Fin 3 → V := fun i => t ×₃ basisVec i
  let Q : V → ℝ := fun v => fderiv ℝ (grad χ) x v ⬝ᵥ v
  have hQ0 : Q 0 = 0 := by simp [Q]
  have hn (i : Fin 3) : t ⬝ᵥ n i = 0 := dot_self_cross t (basisVec i)
  obtain ⟨k, hk⟩ := exists_nonzero_normal ht
  intro htrace
  have hsum : ∑ i, Q (n i) = 0 := by
    simpa [Q, n, eval_fieldJet, hker, htrace] using cross_sum (fieldJet (grad χ) x) t
  have signedSum (q : V → ℝ) (hq0 : q 0 = 0)
      (hp : ∀ v : V, v ≠ 0 → t ⬝ᵥ v = 0 → 0 < q v) : 0 < ∑ i, q (n i) := by
    apply Finset.sum_pos'
    · intro i _
      by_cases hi : n i = 0
      · rw [hi, hq0]
      · exact (hp _ hi (hn i)).le
    · exact ⟨k, Finset.mem_univ _, hp (n k) hk (hn k)⟩
  rcases hdef with hpos | hneg
  · exact (signedSum Q hQ0 hpos).ne' hsum
  · have h := signedSum (fun v => -Q v) (by simp [hQ0])
      (fun v hv ho => neg_pos.mpr (hneg v hv ho))
    simp [Finset.sum_neg_distrib, hsum] at h

/-- Every Hessian kernel vector is tangent when the Hessian is definite on
the normal plane and annihilates the nonzero tangent. -/
theorem kernel_parallel_tangent {χ : V → ℝ} {x t b : V} (ht : t ≠ 0)
    (hker : fderiv ℝ (grad χ) x t = 0) (hdef : NormalDefinite χ x t)
    (hbker : fderiv ℝ (grad χ) x b = 0) : ∃ k : ℝ, b = k • t := by
  let k := (t ⬝ᵥ b) / (t ⬝ᵥ t)
  let n := b - k • t
  have htt : t ⬝ᵥ t ≠ 0 := dotProduct_self_eq_zero.not.mpr ht
  have horth : t ⬝ᵥ n = 0 := by
    simp [n, k, dotProduct_sub, dotProduct_smul, smul_eq_mul, htt]
  have hQ : fderiv ℝ (grad χ) x n ⬝ᵥ n = 0 := by
    simp [n, hbker, hker]
  refine ⟨k, sub_eq_zero.mp ?_⟩
  change n = 0
  by_contra hn
  rcases hdef with hp | hn'
  · exact (hp n hn horth).ne' hQ
  · exact (hn' n hn horth).ne hQ

/-- At a critical point, differentiating the neighbouring first-integral
equation and exchanging mixed derivatives puts the field in the Hessian kernel. -/
theorem field_in_hessian_kernel {χ : V → ℝ} {B : V → V} {x : V}
    (hχ : ContDiffAt ℝ 2 χ x) (hB : DifferentiableAt ℝ B x) (hcritical : grad χ x = 0)
    (hF : (fun y => B y ⬝ᵥ grad χ y) =ᶠ[𝓝 x] fun _ => 0) :
    fderiv ℝ (grad χ) x (B x) = 0 := by
  have hF' : (fun y => fderiv ℝ χ y (B y)) =ᶠ[𝓝 x] fun _ => 0 := by
    simpa only [eval_grad] using hF
  have hfirst (v : V) : fderiv ℝ χ x v = 0 := by rw [← eval_grad, hcritical, dotProduct_zero]
  have hd := (hχ.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have hG : HasFDerivAt (grad χ) (coordGradient.comp (fderiv ℝ (fderiv ℝ χ) x)) x :=
    coordGradient.hasFDerivAt.comp x hd.hasFDerivAt
  have hzero := hF'.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_clm_apply hd hB, fderiv_const] at hzero
  funext i
  have hi := DFunLike.congr_fun hzero (basisVec i)
  change fderiv ℝ χ x (fderiv ℝ B x (basisVec i)) +
    fderiv ℝ (fderiv ℝ χ) x (basisVec i) (B x) = 0 at hi
  rw [hfirst, zero_add] at hi
  rw [hG.fderiv]
  exact (hχ.isSymmSndFDerivAt (by simp) (B x) (basisVec i)).trans hi

#print axioms normal_hessian_trace_ne
#print axioms kernel_parallel_tangent
#print axioms field_in_hessian_kernel
end QSR.AxisHessian
