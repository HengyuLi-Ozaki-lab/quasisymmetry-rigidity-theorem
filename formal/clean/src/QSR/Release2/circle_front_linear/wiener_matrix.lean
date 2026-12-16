import QSR.Release2.circle_front_linear.wiener_hodge
import QSR.Release2.circle_front_linear.wiener_analytic

/-! The deformed Euclidean Hodge equations on the two coefficient-space encodings.
On the source the sequences are W times the physical coefficients; the target uses W=1. -/
noncomputable section
namespace QSR.MagneticWiener
open Complex
open scoped ContDiff Topology

abbrev LowEnd := FourierVector →L[ℂ] FourierVector
private def proj (i : Fin 3) : FourierVector →L[ℂ] FourierL1 := ContinuousLinearMap.proj i
private def place (i : Fin 3) : FourierL1 →L[ℂ] FourierVector :=
  ContinuousLinearMap.single ℂ (fun _ : Fin 3 => FourierL1) i
private def lowProduct := productCLM (fun _ => 1) (fun _ => le_rfl) (fun _ _ => by simp)

private theorem lowProduct_value (x y : FourierL1) (k : Freq) :
    lowProduct x y k=∑' j, x j*y (k-j) := by
  simpa [lowProduct,coefficient] using productCLM_coefficient (fun _ => 1) (fun _ => le_rfl)
    (fun _ _ => by simp) x y k

private def entry (i j : Fin 3) : (FourierL1 →L[ℂ] FourierL1) →L[ℂ] LowEnd :=
  ((ContinuousLinearMap.compL ℂ FourierVector FourierL1 FourierVector) (place i)).comp
    ((ContinuousLinearMap.compL ℂ FourierVector FourierL1 FourierL1).flip (proj j))

private def dComponent (direction component : Fin 3) : FourierVector →L[ℂ] FourierL1 :=
  (derivativeCLM direction).comp (proj component)

/-- Row i and column j contain multiplication by ∂ᵢvⱼ, i.e. (Dv)ᵀ. -/
def transposeGradient : FourierVector →L[ℂ] LowEnd :=
  ∑ i : Fin 3, ∑ j : Fin 3, (entry i j).comp (lowProduct.comp (dComponent i j))

/-- Row i and column j contain multiplication by ∂ⱼvᵢ, the forward Jacobian. -/
def forwardGradient : FourierVector →L[ℂ] LowEnd :=
  ∑ i : Fin 3, ∑ j : Fin 3, (entry i j).comp (lowProduct.comp (dComponent j i))

private theorem entry_apply (i j : Fin 3) (m : FourierL1 →L[ℂ] FourierL1) (y : FourierVector) :
    entry i j m y = Pi.single i (m (y j)) := rfl

theorem gradient_convolution_rows (v y : FourierVector) (i : Fin 3) (k : Freq) :
    transposeGradient v y i k=∑ j : Fin 3, ∑' l, (I*(l i:ℂ)*coefficient weight (v j) l)*y j (k-l) ∧
    forwardGradient v y i k=∑ j : Fin 3, ∑' l, (I*(l j:ℂ)*coefficient weight (v i) l)*y j (k-l) := by
  constructor <;>
    simp [transposeGradient,forwardGradient,ContinuousLinearMap.sum_apply,Finset.sum_apply,entry_apply,
      Pi.single_apply,dComponent,proj,lp.coeFn_sum,lowProduct_value,derivativeCLM_coefficient]

/-- One high-regularity field component's gradient is a vector of unweighted ℓ¹ sequences. -/
def componentGradient (j : Fin 3) : FourierVector →L[ℂ] FourierVector :=
  ContinuousLinearMap.pi (fun i => dComponent i j)

private def afterGradient (i j : Fin 3) : LowEnd →L[ℂ] (FourierVector →L[ℂ] FourierL1) :=
  ((ContinuousLinearMap.compL ℂ FourierVector FourierVector FourierL1) (proj i)).comp
    ((ContinuousLinearMap.compL ℂ FourierVector FourierVector FourierVector).flip (componentGradient j))

/-- Trace and curl of the three column gradients after applying one covector operator. -/
def assembleJacobian : LowEnd →L[ℂ] (FourierVector →L[ℂ] HodgeData) :=
  let inject (out : FourierL1 →L[ℂ] HodgeData) := ContinuousLinearMap.compL ℂ FourierVector FourierL1 HodgeData out
  let d := inject (ContinuousLinearMap.inl ℂ FourierL1 FourierVector)
  let c (i : Fin 3) := inject ((ContinuousLinearMap.inr ℂ FourierL1 FourierVector).comp (place i))
  d.comp (afterGradient 0 0+afterGradient 1 1+afterGradient 2 2) +
    (c 0).comp (afterGradient 1 2-afterGradient 2 1) +
    (c 1).comp (afterGradient 2 0-afterGradient 0 2) +
    (c 2).comp (afterGradient 0 1-afterGradient 1 0)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2000000 in
/-- The assembly contract states all three signs and the direction/component indexing. -/
theorem assemble_rows (A : LowEnd) (F : FourierVector) :
    let d := fun i j : Fin 3 => A (componentGradient j F) i
    assembleJacobian A F=(d 0 0+d 1 1+d 2 2,![d 1 2-d 2 1,d 2 0-d 0 2,d 0 1-d 1 0]) := by
  dsimp only
  apply Prod.ext
  · simp [assembleJacobian,afterGradient,proj,ContinuousLinearMap.compL_apply]
  · funext i
    fin_cases i <;> simp [assembleJacobian,afterGradient,proj,place,ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.single_apply,Pi.single_apply]

theorem assemble_identity : assembleJacobian 1=hodgeDerivative := by
  ext1 F
  rw [assemble_rows]
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> rfl

/-- The inverse transpose acts on each of the three pulled-back scalar gradients. -/
def deformedDerivative (v : FourierVector) : FourierVector →L[ℂ] HodgeData :=
  assembleJacobian (Ring.inverse (1+transposeGradient v))

def matrixDefect (v : FourierVector) : LowEnd := hodgeCLM.comp (hodgeDerivative-deformedDerivative v)

def pushedCurrent (v J₀ : FourierVector) : FourierVector := J₀+forwardGradient v J₀

def matrixData (mean J₀ v : FourierVector) : FourierVector :=
  mean+hodgeCLM (0,pushedCurrent v J₀)

def matrixField (mean J₀ v : FourierVector) : FourierVector :=
  Ring.inverse (1-matrixDefect v) (matrixData mean J₀ v)

theorem matrix_reconstruction_analytic (mean J₀ : FourierVector) :
    matrixDefect 0=0 ∧ AnalyticAt ℂ matrixDefect 0 ∧
    AnalyticAt ℂ (matrixData mean J₀) 0 ∧ AnalyticAt ℂ (matrixField mean J₀) 0 := by
  have eq : matrixDefect=QSR.WienerAnalytic.defect transposeGradient assembleJacobian hodgeCLM := by
    funext v
    simp only [matrixDefect,deformedDerivative,QSR.WienerAnalytic.defect,map_sub,assemble_identity]
  obtain ⟨zero,sm,_,_⟩ := QSR.WienerAnalytic.reconstruction_holomorphic
    transposeGradient assembleJacobian (0 : LowEnd →L[ℂ] HodgeData) hodgeCLM mean
  rw [←eq] at zero sm
  have push : ContDiffAt ℂ ω (fun v => pushedCurrent v J₀) 0 :=
    contDiffAt_const.add ((forwardGradient.contDiff.contDiffAt).clm_apply contDiffAt_const)
  have sg : ContDiffAt ℂ ω (matrixData mean J₀) 0 :=
    contDiffAt_const.add (hodgeCLM.contDiff.contDiffAt.comp _ (contDiffAt_const.prodMk push))
  have inv : AnalyticAt ℂ (fun A : LowEnd => Ring.inverse (1-A)) (matrixDefect 0) := by
    rw [zero];exact analyticAt_inverse_one_sub ℂ _
  exact ⟨zero,sm,sg.analyticAt,((inv.comp sm).contDiffAt.clm_apply sg).analyticAt⟩

/-- A spatially constant vector has only its zero Fourier coefficient. -/
def meanMode (z : Vec) : FourierVector := fun i => lp.single 1 (0:Freq) (z i)

private theorem meanMode_at (z : Vec) (i : Fin 3) (k : Freq) :
    meanMode z i k=if k=0 then z i else 0 := by
  by_cases h : k=0
  · subst k;simp [meanMode,lp.single_apply]
  · simp [meanMode,lp.single_apply,Pi.single_apply,h,Ne.symm h]

/-- The mean is precisely the missing mode in LD, for arbitrary full coefficient families. -/
theorem hodge_with_mean (F : FourierVector) :
    F=meanMode (fun i => F i 0)+hodgeCLM (hodgeDerivative F) := by
  funext i
  apply lp.ext
  funext k
  have eqn := reconstructs_nonconstant_coefficients F i k
  change F i k=meanMode (fun i => F i 0) i k+hodgeCLM (hodgeDerivative F) i k
  rw [meanMode_at]
  have wt : (weight k:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (weight_one_le k)).ne'
  change hodgeCLM (hodgeDerivative F) i k / (weight k:ℂ) = if k=0 then 0 else F i k / (weight k:ℂ) at eqn
  by_cases h : k=0
  · subst k
    simp only [if_true,div_eq_zero_iff] at eqn
    simp [eqn.resolve_right wt]
  · simp only [if_neg h] at eqn ⊢
    rw [zero_add]
    exact (div_left_inj' wt).mp eqn |>.symm

/-- Both Neumann inverses exist throughout one neighbourhood of the zero displacement. -/
theorem local_matrix_invertibility : ∀ᶠ v in 𝓝 (0:FourierVector),
    ‖transposeGradient v‖<1 ∧ ‖matrixDefect v‖<1 := by
  obtain ⟨eqn,sm,_,_⟩ := matrix_reconstruction_analytic 0 0
  have d : ‖matrixDefect 0‖<(1:ℝ) := by simp [eqn]
  have g : ‖transposeGradient 0‖<(1:ℝ) := by simp
  exact (transposeGradient.continuous.continuousAt.norm.eventually_lt continuousAt_const g).and
    (sm.continuousAt.norm.eventually_lt continuousAt_const d)

/-- If the encoded field has the physical zero mode and solves the deformed
Fourier div/curl equations, its coefficients agree with the holomorphic reconstruction. -/
theorem recover_deformed_hodge_field (v J₀ F : FourierVector) (mean : Vec)
    (small : ‖matrixDefect v‖<1) (average : ∀ i, F i 0=mean i)
    (equations : deformedDerivative v F=(0,pushedCurrent v J₀)) :
    F=matrixField (meanMode mean) J₀ v := by
  have remove := hodge_with_mean F
  rw [funext average] at remove
  have rhs : (1-matrixDefect v : LowEnd) F=matrixData (meanMode mean) J₀ v := by
    change F-hodgeCLM (hodgeDerivative F-deformedDerivative v F)=_
    rw [map_sub,equations,matrixData]
    nth_rw 1 [remove]
    abel
  have unit : IsUnit (1-matrixDefect v) := (Units.oneSub _ small).isUnit
  have inverse := Ring.inverse_mul_cancel _ unit
  unfold matrixField
  rw [←rhs]
  exact (congrArg (fun e : LowEnd => e F) inverse).symm

/-- The component gradients are supplied through their *forward covector* equation.
Solving it uses the inverse transpose; the right-hand current uses the forward matrix. -/
theorem recover_from_pulled_gradients (v J₀ F : FourierVector) (mean : Vec)
    (g : Fin 3 → FourierVector) (smallJ : ‖transposeGradient v‖<1) (small : ‖matrixDefect v‖<1)
    (average : ∀ i, F i 0=mean i)
    (chainRule : ∀ j, (1+transposeGradient v : LowEnd) (g j)=componentGradient j F)
    (divergence : g 0 0+g 1 1+g 2 2=0)
    (curl : ![g 2 1-g 1 2,g 0 2-g 2 0,g 1 0-g 0 1]=pushedCurrent v J₀) :
    F=matrixField (meanMode mean) J₀ v := by
  have unit : IsUnit (1+transposeGradient v) := by
    have unit : IsUnit (1-(-(transposeGradient v))) := (Units.oneSub _ (by simpa using smallJ)).isUnit
    simpa only [sub_neg_eq_add] using unit
  have inv := Ring.inverse_mul_cancel _ unit
  have actual (j : Fin 3) : Ring.inverse (1+transposeGradient v) (componentGradient j F)=g j := by
    rw [←chainRule j]
    exact congrArg (fun e : LowEnd => e (g j)) inv
  apply recover_deformed_hodge_field v J₀ F mean small average
  rw [deformedDerivative,assemble_rows]
  simp only [actual,divergence,curl]

#print axioms gradient_convolution_rows
#print axioms assemble_rows
#print axioms assemble_identity
#print axioms matrix_reconstruction_analytic
#print axioms hodge_with_mean
#print axioms local_matrix_invertibility
#print axioms recover_deformed_hodge_field
#print axioms recover_from_pulled_gradients
end QSR.MagneticWiener
