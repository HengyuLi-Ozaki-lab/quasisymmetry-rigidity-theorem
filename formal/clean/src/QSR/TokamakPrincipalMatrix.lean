import QSR.TokamakSecondOrderSystem

/-! The real symmetric principal matrix of the physical outer scalar factor. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.FluxTransport QSR.RotationVariation QSR.TokamakScalarCommutator
open Matrix Set Filter Function
open scoped ContDiff Topology

/-- Symmetric Cartesian matrix of the second-order outer factor. -/
def tokamakPrincipalMatrix (B : Field) (p α : Scalar) (x : V) : Jet :=
  Matrix.of fun j k : Fin 3 => (if j=k then 1 else 0) + (α x / strength B x) *
    (grad (totalPressure p B) x j * B x k + B x j * grad (totalPressure p B) x k)

/-- Lower orders retain their physical values, including the first derivatives of B. -/
def tokamakSymmetricOuterCoefficients (B : Field) (p α : Scalar) : Coefficients
  | .value => tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α) .value
  | .first j => tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α) (.first j)
  | .second j k => fun x => tokamakPrincipalMatrix B p α x j k

theorem tokamak_principal_matrix_symmetric (B : Field) (p α : Scalar) (x : V) :
    (tokamakPrincipalMatrix B p α x).IsSymm := by
  ext i j
  simp only [transpose_apply,tokamakPrincipalMatrix,of_apply]
  by_cases e : i=j
  · subst j; rfl
  · simp only [if_neg e,if_neg (Ne.symm e)]
    ring

theorem tokamak_principal_matrix_axis (B : Field) (p α : Scalar) {x : V} (zero : α x = 0) :
    tokamakPrincipalMatrix B p α x = 1 := by
  ext i j
  simp [tokamakPrincipalMatrix,zero,Matrix.one_apply]

theorem tokamak_principal_matrix_symbol (B : Field) (p α : Scalar) (x ξ : V) :
    ξ ⬝ᵥ (tokamakPrincipalMatrix B p α x *ᵥ ξ) = tokamakEllipticSymbol B p α x ξ := by
  simp [tokamakPrincipalMatrix,tokamakEllipticSymbol,mulVec,dotProduct,Fin.sum_univ_three]
  ring

theorem tokamak_principal_matrix_entry (B : Field) (p α : Scalar) (x : V) (j k : Fin 3) :
    let A := tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α)
    tokamakPrincipalMatrix B p α x j k = (A (.second j k) x + A (.second k j) x)/2 := by
  intro A
  change _ = ((if j=k then 1 else 0) + ((2*α x/strength B x) * (grad (totalPressure p B) x ⬝ᵥ basisVec j)) * B x k +
    ((if k=j then 1 else 0) + ((2*α x/strength B x) * (grad (totalPressure p B) x ⬝ᵥ basisVec k)) * B x j))/2
  simp only [tokamakPrincipalMatrix,of_apply,basisVec,dotProduct_single,mul_one]
  by_cases e : j=k
  · subst k
    simp only [if_pos rfl]
    ring
  · simp only [if_neg e,if_neg (Ne.symm e)]
    ring

private theorem symmetric_partials {f : Scalar} {x : V} (s : ContDiffAt ℝ 2 f x) (j k : Fin 3) :
    derivative (.second j k) f x = derivative (.second k j) f x := by
  have d := (s.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have part (i l : Fin 3) : derivative (.second i l) f x = fderiv ℝ (fderiv ℝ f) x (basisVec i) (basisVec l) :=
    DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ ℝ (basisVec l)).hasFDerivAt.comp x d.hasFDerivAt).fderiv) (basisVec i)
  rw [part,part,s.isSymmSndFDerivAt (by norm_num)]

/-- The physical unsymmetrized and symmetric *pure second-order sums* agree at
the point under the sole regularity assumption C² on the test scalar. -/
theorem tokamak_principal_second_sum (B : Field) (p α : Scalar) {f : Scalar} {x : V} (s : ContDiffAt ℝ 2 f x) :
    (∑ j, ∑ k, tokamakPrincipalMatrix B p α x j k * derivative (.second j k) f x) =
      ∑ j, ∑ k, tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α) (.second j k) x *
        derivative (.second j k) f x := by
  simp only [tokamak_principal_matrix_entry,Fin.sum_univ_three]
  rw [symmetric_partials s 1 0,symmetric_partials s 2 0,symmetric_partials s 2 1]
  ring

/-- The genuine ordered mixed derivatives of a C² test function cancel the entire
antisymmetric part. This identity is for the operator, including the lower orders. -/
theorem tokamak_symmetric_outer_operator (B : Field) (p α : Scalar) {f : Scalar} {x : V} (s : ContDiffAt ℝ 2 f x) :
    scalarOperator (tokamakSymmetricOuterCoefficients B p α) f x =
      scalarOperator (tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α)) f x := by
  rw [scalarOperator,scalarOperator,tokamak_sum_cartesian_terms,tokamak_sum_cartesian_terms]
  congr 1
  exact tokamak_principal_second_sum B p α s

/-- Smoothness on any chosen common domain follows from smoothness of just the ordered
second-order coefficients of the existing physical scalar operator. -/
theorem tokamak_principal_entries_smooth {O : Set V} {B : Field} {p α : Scalar}
    (sm : ∀ j k, ContDiffOn ℝ ∞ (tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α) (.second j k)) O) :
    ∀ j k, ContDiffOn ℝ ∞ (fun y => tokamakPrincipalMatrix B p α y j k) O := by
  intro j k
  have eqn : (fun y => tokamakPrincipalMatrix B p α y j k) = fun y =>
      ((tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α) (.second j k) y) +
       (tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α) (.second k j) y))/2 :=
    funext fun y => tokamak_principal_matrix_entry B p α y j k
  rw [eqn]
  exact ((sm j k).add (sm k j)).div_const 2

theorem tokamak_principal_patch_smooth {O : Set V} {B : Field} {p α η : Scalar}
    {E : V → TokamakFirstJet →L[ℝ] V} (patch : TokamakSecondOrderPatch O B p α η E) :
    ∀ j k, ContDiffOn ℝ ∞ (fun y => tokamakPrincipalMatrix B p α y j k) O :=
  tokamak_principal_entries_smooth fun j k => patch.outerSmooth (.second j k)

/-- The actual second-order system and the real symmetric uniformly elliptic factor
share the same physical coefficients and open set around each original axis point. -/
theorem strongQS_axis_principal_matrix {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ (α η : Scalar) (E : V → TokamakFirstJet →L[ℝ] V), ∀ x ∈ closure Ω, grad ψ x = 0 →
      tokamakPrincipalMatrix B p α x = 1 ∧
      ∃ O : Set V, x ∈ O ∧ O ⊆ Ω ∧ TokamakSecondOrderPatch O B p α η E ∧
        (∀ j k, ContDiffOn ℝ ∞ (fun y => tokamakPrincipalMatrix B p α y j k) O) ∧
        ∀ y ∈ O, (tokamakPrincipalMatrix B p α y).IsSymm ∧
          ∀ ξ : V, (ξ ⬝ᵥ ξ)/2 ≤ ξ ⬝ᵥ (tokamakPrincipalMatrix B p α y *ᵥ ξ) ∧
            ξ ⬝ᵥ (tokamakPrincipalMatrix B p α y *ᵥ ξ) ≤ 3*(ξ ⬝ᵥ ξ)/2 := by
  obtain ⟨α,η,E,axis⟩ := strongQS_axis_second_order_patch ho he hq
  refine ⟨α,η,E,?_⟩
  intro x hx crit
  obtain ⟨zero,O,mark,inside,patch,ell⟩ := axis x hx crit
  refine ⟨tokamak_principal_matrix_axis B p α zero,O,mark,inside,patch,tokamak_principal_patch_smooth patch,?_⟩
  intro y hy
  refine ⟨tokamak_principal_matrix_symmetric B p α y,?_⟩
  intro ξ
  rw [tokamak_principal_matrix_symbol]
  exact ell y hy ξ

#print axioms tokamak_principal_matrix_symmetric
#print axioms tokamak_principal_matrix_axis
#print axioms tokamak_principal_matrix_symbol
#print axioms tokamak_principal_matrix_entry
#print axioms tokamak_principal_second_sum
#print axioms tokamak_symmetric_outer_operator
#print axioms tokamak_principal_entries_smooth
#print axioms tokamak_principal_patch_smooth
#print axioms strongQS_axis_principal_matrix
end QSR.Target
