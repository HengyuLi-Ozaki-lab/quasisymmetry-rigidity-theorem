import QSR.TokamakScalarCommutator
import QSR.TokamakLaplacianPairing
import QSR.TokamakCorrectedSystem

/-! Real Cartesian coefficient arrays for the physical scalar operators
f ↦ b Δf + A(grad(Bf)), including the first derivatives of B. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.RotationVariation QSR.TokamakScalarCommutator Matrix Set Filter
open scoped Topology ContDiff

private def termEquiv : CartesianTerm ≃ Unit ⊕ (Fin 3 ⊕ Fin 3 × Fin 3) where
  toFun
    | .value => .inl ()
    | .first i => .inr (.inl i)
    | .second i j => .inr (.inr (i,j))
  invFun
    | .inl _ => .value
    | .inr (.inl i) => .first i
    | .inr (.inr (i,j)) => .second i j
  left_inv := by rintro (_|_|_); all_goals rfl
  right_inv := by rintro (⟨⟩|(_|⟨_,_⟩)); all_goals rfl

theorem tokamak_sum_cartesian_terms (F : CartesianTerm → ℝ) :
    (∑ t, F t) = F .value + (∑ i, F (.first i)) + ∑ j, ∑ k, F (.second j k) := by
  rw [← Equiv.sum_comp termEquiv.symm F,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [termEquiv,add_assoc]

def tokamakOperatorCoefficients (B : Field) (b : ℝ) (A : V → V →L[ℝ] ℝ) : Coefficients
  | .value => 0
  | .first k => fun x => ∑ j, A x (basisVec j) * fderiv ℝ B x (basisVec j) k
  | .second j k => fun x => (if j=k then b else 0) + A x (basisVec j) * B x k

private theorem cov_basis (M : V →L[ℝ] ℝ) (v : V) :
    M v = ∑ k : Fin 3, M (basisVec k)*v k := by
  rw [show v = ∑ i : Fin 3, v i • basisVec i from (by
    ext j; simp [basisVec,Finset.sum_apply,Pi.single_apply] : (∑ i, v i • basisVec i) = v).symm] at ⊢
  simp [basisVec,Finset.sum_apply,Pi.single_apply,map_sum,mul_comm]

private theorem partial_along {B : Field} {f : Scalar} {x : V} (hb : DifferentiableAt ℝ B x)
    (hf : ContDiffAt ℝ 2 f x) (j : Fin 3) :
    grad (act B f) x j = ∑ k : Fin 3,
      (fderiv ℝ B x (basisVec j) k * cartesianPartial k f x +
       B x k * cartesianPartial j (cartesianPartial k f) x) := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have ev (k : Fin 3) : fderiv ℝ (cartesianPartial k f) x =
      (ContinuousLinearMap.apply ℝ ℝ (basisVec k)).comp (fderiv ℝ (fderiv ℝ f) x) :=
    ((ContinuousLinearMap.apply ℝ ℝ (basisVec k)).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => fderiv ℝ f y (B y)) x (basisVec j) = _
  rw [fderiv_clm_apply hd hb]
  change fderiv ℝ f x (fderiv ℝ B x (basisVec j)) +
    fderiv ℝ (fderiv ℝ f) x (basisVec j) (B x) = _
  rw [cov_basis (fderiv ℝ f x),cov_basis (fderiv ℝ (fderiv ℝ f) x (basisVec j)),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  change _ = _ * fderiv ℝ f x (basisVec k) + _ * fderiv ℝ (cartesianPartial k f) x (basisVec j)
  rw [ev]
  dsimp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply]
  ring

/-- Expanding the two derivatives in A(grad(Bf)) gives a true scalar
non-divergence operator with the physical variable coefficients, including DB. -/
theorem tokamak_physical_scalar_operator {B : Field} {f : Scalar} {x : V} (b : ℝ)
    (A : V → V →L[ℝ] ℝ) (hb : DifferentiableAt ℝ B x) (hf : ContDiffAt ℝ 2 f x) :
    scalarOperator (tokamakOperatorCoefficients B b A) f x =
      b * tokamakLaplacian f x + A x (grad (act B f) x) := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have diag (j : Fin 3) : derivative (.second j j) f x =
      fderiv ℝ (fderiv ℝ f) x (basisVec j) (basisVec j) :=
    DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ ℝ (basisVec j)).hasFDerivAt.comp x hd.hasFDerivAt).fderiv) (basisVec j)
  rw [scalarOperator,tokamak_sum_cartesian_terms,cov_basis _ (grad _ _)]
  simp only [partial_along hb hf,tokamakOperatorCoefficients,derivative,Pi.zero_apply,zero_mul,zero_add]
  simp only [tokamakLaplacian,Fin.sum_univ_three,Fin.isValue,add_mul,mul_add]
  simp only [if_neg (by decide : (0:Fin 3) ≠ 2),if_neg (by decide : (1:Fin 3) ≠ 2),
    if_neg (by decide : (2:Fin 3) ≠ 0),if_neg (by decide : (2:Fin 3) ≠ 1)]
  norm_num [show ∀ j : Fin 3, fderiv ℝ (fderiv ℝ f) x (basisVec j) (basisVec j) =
    cartesianPartial j (cartesianPartial j f) x from fun j => (diag j).symm]
  ring

theorem tokamak_physical_scalar_coefficients_smooth {B : Field} {A : V → V →L[ℝ] ℝ}
    {x : V} (b : ℝ) (hb : ContDiffAt ℝ ∞ B x) (ha : ContDiffAt ℝ ∞ A x) (t : CartesianTerm) :
    ContDiffAt ℝ ∞ (tokamakOperatorCoefficients B b A t) x := by
  cases t with
  | value => exact contDiffAt_const
  | first k =>
    apply ContDiffAt.sum
    intro j _
    exact (ha.clm_apply contDiffAt_const).mul
      (contDiffAt_pi.mp ((hb.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const) k)
  | second j k => exact contDiffAt_const.add ((ha.clm_apply contDiffAt_const).mul (contDiffAt_pi.mp hb k))

#print axioms tokamak_sum_cartesian_terms
#print axioms tokamak_physical_scalar_operator
#print axioms tokamak_physical_scalar_coefficients_smooth
end QSR.Target
