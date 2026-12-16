import QSR.Release2.circle_front_linear.wiener_product
noncomputable section
namespace QSR.MagneticWiener
open Complex
open private multiplyL1 multiplyL1_norm from QSR.Release2.circle_front_linear.wiener_product
abbrev FourierVector := Fin 3 → FourierL1
abbrev HodgeData := FourierL1 × FourierVector

private def diagonal (m : Freq → ℂ) (bound : ∀ k, ‖m k‖≤1) : FourierL1 →L[ℂ] FourierL1 :=
  let lin : FourierL1 →ₗ[ℂ] FourierL1 :=
    { toFun := multiplyL1 m bound
      map_add' := fun x y => lp.ext (funext fun k => mul_add (m k) (x k) (y k))
      map_smul' := fun t x => lp.ext (funext fun k => mul_left_comm (m k) t (x k)) }
  lin.mkContinuous 1 fun x => by simpa only [one_mul] using multiplyL1_norm m bound x

private def symbol (i : Fin 3) (k : Freq) : ℂ := (weight k:ℂ)*leftInverse k 1 0 i

private theorem boundSymbol (i : Fin 3) (k : Freq) : ‖symbol i k / 6‖≤1 := by
  let v := leftInverse k 1 0
  have component : ‖v i‖ ≤ size₁ v := by
    unfold size₁
    fin_cases i
    · change ‖v 0‖ ≤ _
      linarith [norm_nonneg (v 1),norm_nonneg (v 2)]
    · change ‖v 1‖ ≤ _
      linarith [norm_nonneg (v 0),norm_nonneg (v 2)]
    · change ‖v 2‖ ≤ _
      linarith [norm_nonneg (v 0),norm_nonneg (v 1)]
  have pos := zero_lt_one.trans_le (weight_one_le k)
  have est : weight k*size₁ v ≤ 6 := by simpa [weight,v,size₁] using wiener_symbol_bound k 1 0
  have h := (mul_le_mul_of_nonneg_left component pos.le).trans est
  simpa [symbol,norm_div,norm_mul,abs_of_pos pos,div_le_one (by norm_num : (0:ℝ)<6),v] using h

private def potential (i : Fin 3) : FourierL1 →L[ℂ] FourierL1 :=
  (6:ℂ) • diagonal (fun k => symbol i k/6) (boundSymbol i)

private theorem potential_value (i : Fin 3) (x : FourierL1) (k : Freq) :
    potential i x k=symbol i k*x k := by
  change (6:ℂ)*(symbol i k/6*x k)=_
  ring

def hodgeCLM : HodgeData →L[ℂ] FourierVector :=
  let d := ContinuousLinearMap.fst ℂ FourierL1 FourierVector
  let c := fun i : Fin 3 => (ContinuousLinearMap.proj i : FourierVector →L[ℂ] FourierL1).comp
    (ContinuousLinearMap.snd ℂ FourierL1 FourierVector)
  ContinuousLinearMap.pi ![(potential 0).comp d-(potential 1).comp (c 2)+(potential 2).comp (c 1),
    (potential 1).comp d-(potential 2).comp (c 0)+(potential 0).comp (c 2),
    (potential 2).comp d-(potential 0).comp (c 1)+(potential 1).comp (c 0)]

def hodgeDerivative : FourierVector →L[ℂ] HodgeData :=
  let d := fun i j : Fin 3 => (derivativeCLM i).comp (ContinuousLinearMap.proj j : FourierVector →L[ℂ] FourierL1)
  (d 0 0+d 1 1+d 2 2).prod (ContinuousLinearMap.pi ![d 1 2-d 2 1,d 2 0-d 0 2,d 0 1-d 1 0])

theorem hodge_coefficient (h : HodgeData) (i : Fin 3) (k : Freq) :
    coefficient weight (hodgeCLM h i) k = leftInverse k (h.1 k) (fun j => h.2 j k) i := by
  have wt : (weight k:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (weight_one_le k)).ne'
  fin_cases i <;> apply (div_eq_iff wt).mpr <;>
    simp [hodgeCLM, potential_value, symbol, leftInverse, cross, ContinuousLinearMap.pi_apply,
      lp.coeFn_add,lp.coeFn_sub] <;> ring

theorem derivative_coefficients (x : FourierVector) (k : Freq) :
    (hodgeDerivative x).1 k = divSymbol k (fun i => coefficient weight (x i) k) ∧
    (fun i => (hodgeDerivative x).2 i k)=curlSymbol k (fun i => coefficient weight (x i) k) := by
  constructor
  · simp [hodgeDerivative,divSymbol,derivativeCLM_coefficient]; ring
  · funext i
    fin_cases i <;> simp [hodgeDerivative,curlSymbol,cross,derivativeCLM_coefficient] <;> ring

theorem reconstructs_nonconstant_coefficients (x : FourierVector) (i : Fin 3) (k : Freq) :
    coefficient weight (hodgeCLM (hodgeDerivative x) i) k =
    if k=0 then 0 else coefficient weight (x i) k := by
  rw [hodge_coefficient,(derivative_coefficients x k).1,(derivative_coefficients x k).2,
    left_inverse_of_div_curl]
  split <;> rfl

#print axioms hodge_coefficient
#print axioms derivative_coefficients
#print axioms reconstructs_nonconstant_coefficients
end QSR.MagneticWiener
