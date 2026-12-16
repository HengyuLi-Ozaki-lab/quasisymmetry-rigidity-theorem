import QSR.Release2.circle_front_linear.wiener_matrix
import QSR.Release2.circle_front_linear.wiener_evaluation
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Recovery from ordinary Euclidean derivatives on the universal covering space of the flat torus. -/
noncomputable section
namespace QSR.MagneticWiener
open Complex UnitAddTorus MeasureTheory
open private proj dComponent entry entry_apply lowProduct from QSR.Release2.circle_front_linear.wiener_matrix
attribute [local instance] Real.fact_zero_lt_one
local instance release2_circle_front_linear_wiener_physical_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance release2_circle_front_linear_wiener_physical_2 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev PhysicalSpace := Fin 3 → ℝ
abbrev lowValue (p : Torus) := evaluateCLM (fun _ => 1) (fun _ => le_rfl) p
abbrev highValue (p : Torus) := evaluateCLM weight weight_one_le p
def basisDirection (i : Fin 3) : PhysicalSpace := Pi.single i 1

/-- Evaluation commutes with multiplication by the full, spatially variable Jacobian entries. -/
theorem evaluate_jacobian_products (v y : FourierVector) (p : Torus) (i : Fin 3) :
    lowValue p ((transposeGradient v y) i)=∑ j : Fin 3, lowValue p (derivativeCLM i (v j))*lowValue p (y j) ∧
    lowValue p ((forwardGradient v y) i)=∑ j : Fin 3, lowValue p (derivativeCLM j (v i))*lowValue p (y j) := by
  constructor <;>
    simp [transposeGradient,forwardGradient,ContinuousLinearMap.sum_apply,Finset.sum_apply,entry_apply,
      Pi.single_apply,dComponent,proj,lowProduct,lowValue,evaluate_product]

theorem physicalPoint_onto : Function.Surjective physicalPoint := by
  intro p
  have lift (i : Fin 3) : ∃ t : ℝ, (t : UnitAddCircle)=p i := QuotientAddGroup.mk_surjective (p i)
  choose z hz using lift
  refine ⟨fun i => z i*(2*Real.pi), funext fun i => ?_⟩
  simpa [physicalPoint,Real.pi_ne_zero] using hz i

/-- Mean with respect to normalized Haar measure, computed on a representative of each
physical point. Whenever the field is represented by periodic coefficients, the
integrand is independent of the representative. -/
def physicalMean (f : PhysicalSpace → PhysicalSpace) (j : Fin 3) : ℂ :=
  ∫ p : Torus, ((f ((physicalPoint_onto p).choose) j:ℝ):ℂ)

/-- The weighted Fourier derivative equals an entry of the genuine real Fréchet derivative. -/
theorem encoded_physical_jacobian (f : PhysicalSpace → PhysicalSpace) (h : Differentiable ℝ f)
    (a : FourierVector) (rep : ∀ x j, highValue (physicalPoint x) (a j)=(f x j:ℂ))
    (x : PhysicalSpace) (i j : Fin 3) :
    lowValue (physicalPoint x) (derivativeCLM i (a j)) = ((fderiv ℝ f x (basisDirection i) j:ℝ):ℂ) := by
  let path := fun t : ℝ => x+t • basisDirection i
  have curve : HasDerivAt path (basisDirection i) 0 := by
    simpa [path] using (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id (0:ℝ)).smul_const (basisDirection i))
  have point (t : ℝ) : physicalLine x i t=physicalPoint (path t) := by
    apply congrArg physicalPoint
    funext l
    by_cases eqn : l=i <;> simp [path,basisDirection,Pi.single_apply,eqn]
  have origin : path 0=x := by simp [path]
  have actual := ((Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) j)).hasFDerivAt
    |>.comp (path 0) (h (path 0)).hasFDerivAt).comp_hasDerivAt (0:ℝ) curve
  have known := evaluate_physical_derivative (a j) x i 0
  simp_rw [point, rep] at known
  simpa [origin] using known.unique actual

private theorem evaluate_constant (z : Vec) (p : Torus) (j : Fin 3) :
    lowValue p (meanMode z j)=z j := by
  change (∑' k, coefficient (fun _ => 1) (meanMode z j) k * mFourier k p)=_
  rw [tsum_eq_single 0]
  · simp [coefficient,meanMode,lp.single_apply,mFourier_zero]
  · intro b hb
    simp [coefficient,meanMode,lp.single_apply,Pi.single_apply,hb,Ne.symm hb]

private theorem plus_transpose_unit (v : FourierVector) (small : ‖transposeGradient v‖<1) :
    IsUnit (1+transposeGradient v) := by
  have h : IsUnit (1-(-(transposeGradient v))) := (Units.oneSub _ (by simpa using small)).isUnit
  simpa only [sub_neg_eq_add] using h

def covectorMatrix (v : FourierVector) (p : Torus) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => (if i=j then 1 else 0)+lowValue p (derivativeCLM i (v j))

private theorem evaluate_transpose (v y : FourierVector) (p : Torus) :
    (fun i => lowValue p (((1+transposeGradient v : LowEnd) y) i)) =
      (covectorMatrix v p).mulVecLin (fun j => lowValue p (y j)) := by
  funext i
  change lowValue p (y i+transposeGradient v y i) = ∑ j : Fin 3, covectorMatrix v p i j * lowValue p (y j)
  rw [map_add,(evaluate_jacobian_products v y p i).1]
  simp [covectorMatrix,add_mul,Finset.sum_add_distrib,ite_mul]

/-- Smallness in the Fourier operator norm already forces invertibility at every physical point. -/
theorem pointwise_covector_injective (v : FourierVector) (small : ‖transposeGradient v‖<1) (p : Torus) :
    Function.Injective (covectorMatrix v p).mulVecLin := by
  apply LinearMap.injective_iff_surjective.mpr
  intro z
  let u : LowEnd := 1+transposeGradient v
  let b := Ring.inverse u (meanMode z)
  refine ⟨fun j => lowValue p (b j),?_⟩
  have cancel : u b=meanMode z := congrArg (fun A : LowEnd => A (meanMode z))
    (Ring.mul_inverse_cancel _ (plus_transpose_unit v small))
  rw [←evaluate_transpose,show (1+transposeGradient v : LowEnd) b=meanMode z from cancel]
  exact funext (evaluate_constant z p)

private theorem real_linear_on_coordinates (A : PhysicalSpace →L[ℝ] PhysicalSpace)
    (u : PhysicalSpace) (j : Fin 3) :
    ((A u j:ℝ):ℂ)=∑ l : Fin 3, (u l:ℂ)*((A (basisDirection l) j:ℝ):ℂ) := by
  have expand : (∑ l : Fin 3, u l • basisDirection l)=u := by
    funext i
    simp [basisDirection,Finset.sum_apply,Pi.single_apply,smul_ite]
  conv_lhs => rw [←expand]
  simp [map_sum,Finset.sum_apply]

private theorem covectorMatrix_eq (η : PhysicalSpace → PhysicalSpace) (diff : Differentiable ℝ η)
    (v : FourierVector) (displ : ∀ x j, highValue (physicalPoint x) (v j)=((η x j-x j:ℝ):ℂ))
    (x : PhysicalSpace) (i j : Fin 3) :
    covectorMatrix v (physicalPoint x) i j=((fderiv ℝ η x (basisDirection i) j:ℝ):ℂ) := by
  have d := encoded_physical_jacobian (fun y => η y - id y) (diff.sub differentiable_id) v displ x i j
  rw [fderiv_sub (diff x) differentiableAt_id, fderiv_id] at d
  rw [covectorMatrix,d]
  by_cases h : i=j <;> simp [basisDirection,Pi.single_apply,h,Ne.symm,sub_eq_add_neg]

private theorem evaluate_push (η : PhysicalSpace → PhysicalSpace) (diff : Differentiable ℝ η)
    (v J₀ : FourierVector) (J : PhysicalSpace → PhysicalSpace)
    (displ : ∀ x j, highValue (physicalPoint x) (v j)=((η x j-x j:ℝ):ℂ))
    (current : ∀ x j, lowValue (physicalPoint x) (J₀ j)=(J x j:ℂ)) (x : PhysicalSpace) (i : Fin 3) :
    lowValue (physicalPoint x) (pushedCurrent v J₀ i)=((fderiv ℝ η x (J x) i:ℝ):ℂ) := by
  change lowValue _ (J₀ i + forwardGradient v J₀ i)=_
  rw [map_add,(evaluate_jacobian_products v J₀ _ i).2,real_linear_on_coordinates]
  conv_rhs => enter [2,j]; rw [←covectorMatrix_eq η diff v displ x j i]
  simp [covectorMatrix, mul_add, Finset.sum_add_distrib, mul_ite, current,mul_comm]

theorem mean_of_representation (a : FourierVector) (f : PhysicalSpace → PhysicalSpace)
    (rep : ∀ x j, highValue (physicalPoint x) (a j)=(f x j:ℂ)) (j : Fin 3) :
    a j 0=physicalMean f j := by
  have same (p : Torus) : highValue p (a j)=(f (physicalPoint_onto p).choose j:ℂ) := by
    have hh := rep ((physicalPoint_onto p).choose) j
    rw [(physicalPoint_onto p).choose_spec] at hh
    exact hh
  have eqn := coefficient_of_evaluation weight_one_le (a j) 0
  have one : weight 0=1 := by norm_num [weight,length₁]
  simp only [coefficient,one,ofReal_one,div_one,mFourierCoeff,neg_zero,mFourier_zero,ContinuousMap.one_apply,one_smul] at eqn
  unfold physicalMean
  rw [←eqn]
  exact integral_congr_ae (Filter.Eventually.of_forall same)

def physicalDivergence (B : PhysicalSpace → PhysicalSpace) (x : PhysicalSpace) : ℝ :=
  fderiv ℝ B x (basisDirection 0) 0 + fderiv ℝ B x (basisDirection 1) 1 + fderiv ℝ B x (basisDirection 2) 2

def physicalCurl (B : PhysicalSpace → PhysicalSpace) (x : PhysicalSpace) : PhysicalSpace :=
  let a := fun i j => fderiv ℝ B x (basisDirection i) j
  ![a 1 2-a 2 1, a 2 0-a 0 2, a 0 1-a 1 0]

/-- For this individual time slice only the displacement, the actual field composed with the
flow map, and the initial current require Fourier encodings. The pulled-back derivative of B
is recovered rather than stipulated. Both the divergence and curl use the ordinary real
Fréchet derivative in the current physical coordinates. -/
theorem recover_euclidean_pullback
    (η B J : PhysicalSpace → PhysicalSpace) (hη : Differentiable ℝ η) (hB : Differentiable ℝ B)
    (v F J₀ : FourierVector)
    (displ : ∀ x j, highValue (physicalPoint x) (v j)=((η x j-x j:ℝ):ℂ))
    (field : ∀ x j, highValue (physicalPoint x) (F j)=(B (η x) j:ℂ))
    (current : ∀ x j, lowValue (physicalPoint x) (J₀ j)=(J x j:ℂ))
    (div : ∀ x, physicalDivergence B (η x)=0)
    (transport : ∀ x, physicalCurl B (η x)=fderiv ℝ η x (J x))
    (smallJ : ‖transposeGradient v‖<1) (small : ‖matrixDefect v‖<1) :
    F=matrixField (meanMode (physicalMean (B ∘ η))) J₀ v := by
  let u : LowEnd := 1+transposeGradient v
  let g := fun j => Ring.inverse u (componentGradient j F)
  have cancel := Ring.mul_inverse_cancel _ (plus_transpose_unit v smallJ)
  have chain (j : Fin 3) : u (g j)=componentGradient j F :=
    congrArg (fun A : LowEnd => A (componentGradient j F)) cancel
  have physical (j : Fin 3) (x : PhysicalSpace) :
      (fun i => lowValue (physicalPoint x) (g j i))=
      (fun i => ((fderiv ℝ B (η x) (basisDirection i) j:ℝ):ℂ)) := by
    apply pointwise_covector_injective v smallJ (physicalPoint x)
    rw [←evaluate_transpose,show (1+transposeGradient v : LowEnd) (g j)=componentGradient j F from chain j]
    funext i
    change lowValue _ (derivativeCLM i (F j))=∑ l : Fin 3,
      covectorMatrix v (physicalPoint x) i l * ((fderiv ℝ B (η x) (basisDirection l) j:ℝ):ℂ)
    rw [encoded_physical_jacobian (B ∘ η) (hB.comp hη) F field, fderiv_comp x (hB _) (hη _)]
    simp only [ContinuousLinearMap.comp_apply,covectorMatrix_eq η hη v displ]
    exact real_linear_on_coordinates _ _ _
  have values (j i : Fin 3) (x : PhysicalSpace) := congrFun (physical j x) i
  apply recover_from_pulled_gradients v J₀ F (physicalMean (B ∘ η)) g smallJ small
    (mean_of_representation F (B ∘ η) field) chain
  · apply evaluation_injective (fun _ => le_rfl)
    intro p
    obtain ⟨x,rfl⟩ := physicalPoint_onto p
    change lowValue _ _=lowValue _ _
    simp only [map_zero,map_add,values]
    exact_mod_cast div x
  · funext i
    apply evaluation_injective (fun _ => le_rfl)
    intro p
    obtain ⟨x,rfl⟩ := physicalPoint_onto p
    change lowValue _ _=lowValue _ _
    rw [evaluate_push η hη v J₀ J displ current,←transport x]
    fin_cases i <;> simp [physicalCurl,map_sub,values]


/-- A physical torus transformation that preserves Haar measure preserves the actual field mean.
The periodicity condition is stated on the covering space, and the torus map is the quotient of η. -/
theorem physicalMean_invariant (η B : PhysicalSpace → PhysicalSpace) (T : Torus ≃ᵐ Torus)
    (preserves : MeasurePreserving T volume volume)
    (descends : ∀ x, T (physicalPoint x)=physicalPoint (η x))
    (periodic : ∀ x y, physicalPoint x=physicalPoint y → B x=B y) :
    physicalMean (B ∘ η)=physicalMean B := by
  funext j
  let rep := fun p : Torus => (physicalPoint_onto p).choose
  have right (p : Torus) : physicalPoint (rep p)=p := (physicalPoint_onto p).choose_spec
  have same (p : Torus) : B (η (rep p))=B (rep (T p)) := by
    apply periodic
    rw [←descends,right,right]
  change (∫ p : Torus, ((B (η (rep p)) j:ℝ):ℂ))=∫ p : Torus, ((B (rep p) j:ℝ):ℂ)
  simp_rw [same]
  exact preserves.integral_comp' (fun p => ((B (rep p) j:ℝ):ℂ))

#print axioms physicalMean_invariant
#print axioms evaluate_jacobian_products
#print axioms physicalPoint_onto
#print axioms encoded_physical_jacobian
#print axioms pointwise_covector_injective
#print axioms mean_of_representation
#print axioms recover_euclidean_pullback
end QSR.MagneticWiener
