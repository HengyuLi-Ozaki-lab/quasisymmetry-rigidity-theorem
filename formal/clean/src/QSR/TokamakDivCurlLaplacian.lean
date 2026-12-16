import QSR.RotationCurl

/-! The vector Laplacian in physical Cartesian coordinates, and the exact
derivative and lower-order terms obtained from a common scalar in div and curl. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Current QSR.RotationVariation Matrix Filter Set
open scoped Topology ContDiff
open private current_hasFDerivAt from QSR.Current
open private current_smul current_add from QSR.RotationCurl

def tokamakLaplacian {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : V → E) (x : V) : E :=
  ∑ i : Fin 3, fderiv ℝ (fderiv ℝ f) x (basisVec i) (basisVec i)

private def traceDerivative : (V →L[ℝ] V) →L[ℝ] ℝ :=
  ∑ i : Fin 3, (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℝ V (basisVec i))

private theorem trace_eq (F : Field) : (fun y => (fieldJet F y).trace) = traceDerivative ∘ fderiv ℝ F := by
  funext y
  simp [Matrix.trace,Matrix.diag,fieldJet,traceDerivative,Function.comp_def,ContinuousLinearMap.sum_apply]

theorem tokamak_div_curl_laplacian {U : Field} {x : V} (hu : ContDiffAt ℝ 2 U x) :
    tokamakLaplacian U x = grad (fun y => (fieldJet U y).trace) x - current (current U) x := by
  let H := fun i j : Fin 3 => fderiv ℝ (fderiv ℝ U) x (basisVec i) (basisVec j)
  have sym (i j k : Fin 3) : H i j k = H j i k :=
    congrFun (hu.isSymmSndFDerivAt (by simp) (basisVec i) (basisVec j)) k
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have tr (i : Fin 3) : grad (fun y => (fieldJet U y).trace) x i =
      H i 0 0 + H i 1 1 + H i 2 2 := by
    rw [grad,trace_eq,(traceDerivative.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
    simp [traceDerivative,Fin.sum_univ_three,H]
  have c0 : current (current U) x 0 = H 1 0 1 - H 1 1 0 - (H 2 2 0 - H 2 0 2) := by
    simp only [current,fieldJet,curl,(current_hasFDerivAt hu).fderiv]
    rfl
  have c1 : current (current U) x 1 = H 2 1 2 - H 2 2 1 - (H 0 0 1 - H 0 1 0) := by
    change fderiv ℝ (current U) x (basisVec 2) 0 - fderiv ℝ (current U) x (basisVec 0) 2 = _
    rw [(current_hasFDerivAt hu).fderiv]
    rfl
  have c2 : current (current U) x 2 = H 0 2 0 - H 0 0 2 - (H 1 1 2 - H 1 2 1) := by
    change fderiv ℝ (current U) x (basisVec 0) 1 - fderiv ℝ (current U) x (basisVec 1) 0 = _
    rw [(current_hasFDerivAt hu).fderiv]
    rfl
  funext i
  change (∑ j : Fin 3, H j j) i = _
  simp only [Fin.sum_univ_three,Pi.add_apply,Pi.sub_apply,tr]
  let eqn (k : Fin 3) : Prop := H 0 0 k + H 1 1 k + H 2 2 k =
    H k 0 0 + H k 1 1 + H k 2 2 - current (current U) x k
  change eqn i
  fin_cases i
  · change eqn 0
    unfold eqn
    rw [c0]
    linear_combination sym 1 0 1 + sym 2 0 2
  · change eqn 1
    unfold eqn
    rw [c1]
    linear_combination sym 0 1 0 + sym 2 1 2
  · change eqn 2
    unfold eqn
    rw [c2]
    linear_combination sym 0 2 0 + sym 1 2 1

/-- If div and curl consist of a common scalar v and known lower-order
fields d₀,c₀, differentiating them gives exactly one occurrence of grad v.
For the corrected system v=B(s); the displayed remaining terms only
differentiate d₀,c₀ once. All equalities before differentiation are germs. -/
theorem tokamak_laplacian_from_div_curl {U P c₀ : Field} {d v d₀ : Scalar} {x : V}
    (hu : ContDiffAt ℝ 2 U x) (hp : DifferentiableAt ℝ P x)
    (hd : DifferentiableAt ℝ d x) (hv : DifferentiableAt ℝ v x)
    (hl : DifferentiableAt ℝ d₀ x) (hc : DifferentiableAt ℝ c₀ x)
    (divEq : (fun y => (fieldJet U y).trace) =ᶠ[𝓝 x] fun y => d y*v y+d₀ y)
    (curlEq : current U =ᶠ[𝓝 x] fun y => v y • P y + c₀ y) :
    tokamakLaplacian U x = (d x • grad v x - grad v x ×₃ P x) +
      (v x • (grad d x - current P x) + grad d₀ x - current c₀ x) := by
  have divG : grad (fun y => (fieldJet U y).trace) x =
      d x • grad v x + v x • grad d x + grad d₀ x := by
    funext i
    simp only [grad,divEq.fderiv_eq,fderiv_add (hd.mul hv) hl,fderiv_mul hd hv,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have curlC : current (current U) x = grad v x ×₃ P x + v x • current P x + current c₀ x := by
    have eqjet : fieldJet (current U) x = fieldJet (fun y => v y • P y + c₀ y) x := by
      exact congrArg (fun D : V →L[ℝ] V => fun i => D (basisVec i)) (curlEq.fderiv_eq (𝕜 := ℝ))
    rw [show current (current U) x = current (fun y => v y • P y + c₀ y) x from congrArg curl eqjet,
      current_add (hv.smul hp) hc,current_smul hv hp]
  rw [tokamak_div_curl_laplacian hu,divG,curlC,smul_sub]
  abel

#print axioms tokamak_div_curl_laplacian
#print axioms tokamak_laplacian_from_div_curl
end QSR.Target
