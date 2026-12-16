import QSR.TokamakRellich
import QSR.TokamakFourthOrderInequality
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Identification of the conjugated Cartesian divergence operator and of
the first-order drift for the physical nondivergence principal factor. -/
noncomputable section
namespace QSR.TokamakRellich
open QSR.LocalJet QSR.Target QSR.TokamakScalarCommutator Matrix Filter Set
open scoped ContDiff Topology
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open private matrixAction matrix_sym div_add from QSR.TokamakRellich

def energy (A : V → Jet) (φ : Scalar) (x : V) := grad φ x ⬝ᵥ flux A φ x

def drift (A : V → Jet) (x : V) : V :=
  ∑ i : Fin 3, (fderiv ℝ A x (basisVec i)) i

private theorem gu_smooth {f : Scalar} {x : V} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (grad f) x := coordGradient.contDiff.contDiffAt.comp x (h.fderiv_right (by simp))

private theorem flux_diff {A : V → Jet} {f : Scalar} {x : V}
    (hA : DifferentiableAt ℝ A x) (hf : ContDiffAt ℝ ∞ f x) :
    DifferentiableAt ℝ (flux A f) x := by
  change DifferentiableAt ℝ (fun z => matrixAction (A z) (grad f z)) x
  exact (matrixAction.differentiableAt.comp x hA).clm_apply ((gu_smooth hf).differentiableAt (by simp))

/-- No coefficients outside the evaluation neighborhood enter the conjugation. -/
theorem exponential_conjugation {A : V → Jet} {φ v : Scalar} {x : V} (hA : DifferentiableAt ℝ A x)
    (sym : (A x).IsSymm) (hφ : ContDiffAt ℝ ∞ φ x) (hv : ContDiffAt ℝ ∞ v x) :
    Real.exp (φ x) * div (flux A (fun z => Real.exp (-φ z)*v z)) x =
      symPart A (energy A φ) v x + skewPart (flux A φ) v x := by
  let u := fun z => Real.exp (-φ z)
  let F := flux A v
  let b := flux A φ
  let c := fun z => -(u z*v z)
  have diffExp (z : V) (dφ : DifferentiableAt ℝ φ z) : DifferentiableAt ℝ u z := dφ.neg.exp
  have de (z w : V) (dφ : DifferentiableAt ℝ φ z) :
      fderiv ℝ u z w = -u z * fderiv ℝ φ z w := by
    change fderiv ℝ (fun z => Real.exp (-φ z)) z w = _
    rw [dφ.hasFDerivAt.neg.exp.fderiv]
    simp [u]
  have one {z : V} (dφ : DifferentiableAt ℝ φ z) (dv : DifferentiableAt ℝ v z) :
      grad (fun z => u z*v z) z = u z • grad v z + c z • grad φ z := by
    ext i
    simp only [grad,Pi.add_apply,Pi.smul_apply,smul_eq_mul,c]
    rw [((diffExp z dφ).hasFDerivAt.mul dv.hasFDerivAt).fderiv]
    simp [de z _ dφ]
    ring
  have near : flux A (fun z => u z*v z) =ᶠ[𝓝 x] fun z => u z • F z + c z • b z := by
    have p1 := (hφ.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)
    have v1 := (hv.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)
    filter_upwards [p1,v1] with z hz ht
    simp [F,b,flux,one (hz.differentiableAt le_rfl) (ht.differentiableAt le_rfl),mulVec_add,mulVec_smul]
  have dφ := hφ.differentiableAt (by simp : (1:WithTop ℕ∞) ≤ ∞)
  have dv := hv.differentiableAt (by simp : (1:WithTop ℕ∞) ≤ ∞)
  have du := diffExp x dφ
  have dc : DifferentiableAt ℝ c x := (du.mul dv).neg
  have dF := flux_diff hA hv
  have db := flux_diff hA hφ
  have DD : div (flux A (fun z => u z*v z)) x =
      (fderiv ℝ u x (F x) + u x*div F x) + (fderiv ℝ c x (b x) + c x*div b x) := by
    have agree : div (flux A (fun z => u z*v z)) x = div (fun z => u z • F z + c z • b z) x := by
      simp only [div,Matrix.trace,Matrix.diag,fieldJet,near.fderiv_eq (𝕜:=ℝ)]
    rw [agree,div_add (du.smul dF) (dc.smul db)]
    exact congrArg₂ (·+·) (QSR.VacuumRank.div_smul du dF) (QSR.VacuumRank.div_smul dc db)
  have cross : fderiv ℝ φ x (F x) = b x ⬝ᵥ grad v x := by
    rw [← eval_grad,dotProduct_comm]
    exact (matrix_sym sym _ _).trans (dotProduct_comm _ _)
  have cder : fderiv ℝ c x (b x) =
      u x*(b x ⬝ᵥ grad φ x)*v x - u x*(b x ⬝ᵥ grad v x) := by
    change fderiv ℝ (fun z => -(u z*v z)) x (b x) = _
    rw [(du.hasFDerivAt.mul dv.hasFDerivAt).neg.fderiv,eval_grad,eval_grad]
    simp [de x _ dφ]; ring
  change Real.exp (φ x) * div (flux A (fun z => u z*v z)) x = _
  rw [DD,de x _ dφ,cross,cder]
  have inv : Real.exp (φ x)*u x = 1 := by simp [u,Real.exp_neg]
  change _ = div F x + ((grad φ x ⬝ᵥ b x)*v x) + (-2*(b x ⬝ᵥ grad v x)-div b x*v x)
  dsimp only [c]
  rw [dotProduct_comm (grad φ x)]
  linear_combination (div F x + (b x ⬝ᵥ grad φ x)*v x - 2*(b x ⬝ᵥ grad v x) - div b x*v x)*inv

/-- Divergence form equals the pure coordinate Hessian contraction plus the
actual coefficient drift. No derivative of a symmetrization choice is dropped. -/
theorem divergence_expansion {A : V → Jet} {v : Scalar} {x : V}
    (hA : DifferentiableAt ℝ A x) (hv : ContDiffAt ℝ ∞ v x) :
    div (flux A v) x = (∑ i, ∑ j, A x i j * derivative (.second i j) v x) + drift A x ⬝ᵥ grad v x := by
  have du := (gu_smooth hv).differentiableAt (by simp : (1:WithTop ℕ∞) ≤ ∞)
  have prod (w : V) : fderiv ℝ (flux A v) x w =
      A x *ᵥ (fderiv ℝ (grad v) x w) + fderiv ℝ A x w *ᵥ grad v x := by
    change fderiv ℝ (fun z => matrixAction (A z) (grad v z)) x w = _
    rw [matrixAction.fderiv_of_bilinear hA du]
    rfl
  have hess (i j : Fin 3) : (fderiv ℝ (grad v) x (basisVec i)) j = derivative (.second i j) v x := by
    have h := ((ContinuousLinearMap.proj j : V →L[ℝ] ℝ).hasFDerivAt.comp x du.hasFDerivAt).fderiv
    exact (DFunLike.congr_fun h (basisVec i)).symm
  simp only [div,Matrix.trace,Matrix.diag,fieldJet,prod,Pi.add_apply,Finset.sum_add_distrib,drift,
    Matrix.mulVec,dotProduct,hess,Finset.sum_apply,Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]

theorem physical_divergence_expansion {B : Field} {p α v : Scalar} {x : V}
    (hA : DifferentiableAt ℝ (tokamakPrincipalMatrix B p α) x) (hv : ContDiffAt ℝ ∞ v x) :
    let A := tokamakPrincipalMatrix B p α
    let L := tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α)
    div (flux A v) x = tokamakPrincipalAction L v x + drift A x ⬝ᵥ grad v x := by
  dsimp only
  rw [divergence_expansion hA hv,tokamak_principal_second_sum B p α (hv.of_le (WithTop.coe_le_coe.mpr le_top))]
  rfl

open MeasureTheory
open private away div_smooth from QSR.TokamakRellich

/-- Completed-square estimate for the very same pure Hessian contraction and
its coefficient drift. The local smoothness of the weight on the test support
permits the actual logarithmic Carleman weights singular at the axis mark. -/
theorem physical_rellich_estimate {B : Field} {p α φ m v : Scalar}
    (compact : HasCompactSupport v) (sv : ContDiff ℝ ∞ v)
    (smooth : ∀ x ∈ tsupport v, ContDiffAt ℝ ∞ (tokamakPrincipalMatrix B p α) x ∧
      ContDiffAt ℝ ∞ φ x ∧ ContDiffAt ℝ ∞ m x) :
    let A := tokamakPrincipalMatrix B p α
    let L := tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α)
    let b := flux A φ
    let q := energy A φ
    let test := fun z => Real.exp (-φ z)*v z
    (∫ x, (symPart A q v x)^2/2 + (skewPart b v x)^2 + bulk A b q m v x-2*(m x*v x)^2) ≤
      ∫ x, (Real.exp (φ x)*(tokamakPrincipalAction L test x + drift A x ⬝ᵥ grad test x))^2 := by
  intro A L b q test
  have data (x : V) (hx : x ∈ tsupport v) : ContDiffAt ℝ ∞ A x ∧ (A x).IsSymm ∧
      ContDiffAt ℝ ∞ b x ∧ ContDiffAt ℝ ∞ q x ∧ ContDiffAt ℝ ∞ m x := by
    obtain ⟨ca,cφ,cm⟩ := smooth x hx
    have cb : ContDiffAt ℝ ∞ b x := by
      change ContDiffAt ℝ ∞ (fun z => matrixAction (A z) (grad φ z)) x
      exact (matrixAction.contDiff.contDiffAt.comp _ ca).clm_apply (gu_smooth cφ)
    exact ⟨ca,tokamak_principal_matrix_symmetric B p α x,cb,
      (dotCLM.contDiff.contDiffAt.comp _ (gu_smooth cφ)).clm_apply cb,cm⟩
  refine (rellich_completed_square compact sv data).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with x
  by_cases inside : x ∈ tsupport v
  · obtain ⟨ca,cφ,_⟩ := smooth x inside
    have da := ca.differentiableAt (by simp : (1:WithTop ℕ∞) ≤ ∞)
    have st : ContDiffAt ℝ ∞ test x := cφ.neg.exp.mul sv.contDiffAt
    have eqn := exponential_conjugation da (tokamak_principal_matrix_symmetric B p α x) cφ
      (sv.contDiffAt (x:=x))
    change Real.exp (φ x)*div (flux A test) x = symPart A q v x+skewPart b v x at eqn
    rw [physical_divergence_expansion da st] at eqn
    exact congrArg (fun r : ℝ => r^2) eqn.symm
  obtain ⟨_,s0,t0,_⟩ := away (A:=A) (b:=b) (q:=q) (m:=m) inside
  have z : test =ᶠ[𝓝 x] 0 := by
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp inside] with y hy
    simp [test,hy]
  have first (j : Fin 3) : cartesianPartial j test =ᶠ[𝓝 x] 0 := by
    filter_upwards [z.fderiv (𝕜:=ℝ)] with y hy
    simp [cartesianPartial,hy]
  have dd (i j : Fin 3) : derivative (.second i j) test x = 0 := by
    simp [derivative,cartesianPartial,(first j).fderiv_eq (𝕜:=ℝ)]
  have gg : grad test x = 0 := by ext j; simp [grad,z.fderiv_eq (𝕜:=ℝ)]
  simp [s0.self_of_nhds,t0.self_of_nhds,tokamakPrincipalAction,dd,gg]

/-- Original physical quantifiers: the fourth-order PDE bound and the energy
estimate for its outer factor hold on the same patch with the same α. -/
theorem strongQS_axis_rellich_estimate {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ α : Scalar, ∀ x ∈ closure Ω, grad ψ x = 0 → ∃ (O : Set V) (C : ℝ),
      IsOpen O ∧ x ∈ O ∧ O ⊆ Ω ∧ 0 < C ∧ tokamakPrincipalMatrix B p α x = 1 ∧
      (∀ y ∈ O, TokamakFourthOrderBounds B p α y C) ∧
      ∀ (φ m v : Scalar), HasCompactSupport v → tsupport v ⊆ O → ContDiff ℝ ∞ v →
        (∀ z ∈ tsupport v, ContDiffAt ℝ ∞ φ z ∧ ContDiffAt ℝ ∞ m z) →
        let A := tokamakPrincipalMatrix B p α
        let L := tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α)
        let b := flux A φ
        let q := energy A φ
        let test := fun z => Real.exp (-φ z)*v z
        (∫ z, (symPart A q v z)^2/2+(skewPart b v z)^2+bulk A b q m v z-2*(m z*v z)^2) ≤
          ∫ z, (Real.exp (φ z)*(tokamakPrincipalAction L test z+drift A z ⬝ᵥ grad test z))^2 := by
  obtain ⟨α,axis⟩ := strongQS_axis_fourth_order_inequality ho he hq
  refine ⟨α,?_⟩
  intro x hx critical
  obtain ⟨zero,O,C,op,mark,within,pos,_,coe,loc⟩ := axis x hx critical
  refine ⟨O,C,op,mark,within,pos,tokamak_principal_matrix_axis B p α zero,fun y hy => (loc y hy).1,?_⟩
  intro φ m v compact inside sv weights
  apply physical_rellich_estimate compact sv
  intro z hz
  refine ⟨?_,weights z hz⟩
  have entries := tokamak_principal_entries_smooth (B:=B) (p:=p) (α:=α)
    (fun i j => coe (.second i j))
  change ContDiffAt ℝ ∞ (fun y (i j : Fin 3) => tokamakPrincipalMatrix B p α y i j) z
  exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    (entries i j).contDiffAt (op.mem_nhds (inside hz))

#print axioms physical_rellich_estimate
#print axioms strongQS_axis_rellich_estimate
#print axioms exponential_conjugation
#print axioms divergence_expansion
#print axioms physical_divergence_expansion
end QSR.TokamakRellich
