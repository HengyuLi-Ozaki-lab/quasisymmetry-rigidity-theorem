import QSR.Release2.circle_front_linear.wiener_symbol

/-! Infinite convolution on the same three-dimensional frequency lattice as the div–curl symbol. -/
noncomputable section
namespace QSR.MagneticWiener
open Function

def weight (k : Freq) : ℝ := 1+length₁ k

theorem weight_one_le (k : Freq) : 1≤weight k := by
  unfold weight length₁
  linarith [abs_nonneg (k 0:ℝ),abs_nonneg (k 1:ℝ),abs_nonneg (k 2:ℝ)]

theorem lattice_weight_bound (k j : Freq) : weight k≤weight j*weight (k-j) := by
  have tri (i : Fin 3) : |(k i:ℝ)|≤|(j i:ℝ)|+|((k-j) i:ℝ)| := by
    have eqn : (k i:ℝ)=(j i:ℝ)+((k-j) i:ℝ) := by simp
    calc |(k i:ℝ)|=|(j i:ℝ)+((k-j) i:ℝ)| := congrArg abs eqn
         _ ≤ _ := abs_add_le .. 
  have sub : length₁ k≤length₁ j+length₁ (k-j) := by
    unfold length₁
    linarith [tri 0,tri 1,tri 2]
  have nz (t : Freq) : 0≤length₁ t := by unfold length₁; positivity
  unfold weight
  nlinarith [mul_nonneg (nz j) (nz (k-j))]

private def summandIndices : Freq × Freq ≃ Freq × Freq where
  toFun p := (p.2,p.1-p.2)
  invFun p := (p.2+p.1,p.1)
  left_inv := by rintro ⟨k,j⟩; simp
  right_inv := by rintro ⟨j,l⟩; simp

def convolution {A : Type*} [NormedRing A] (f g : Freq→A) (k : Freq) : A :=
  ∑' j, f j*g (k-j)

def mass {A : Type*} [NormedRing A] (W : Freq→ℝ) (f : Freq→A) : ℝ :=
  ∑' j, W j*‖f j‖

/-- Different input/output weights are allowed. The majorant is summable on
the entire product lattice, before collecting the terms of each output mode. -/
theorem weighted_convolution {A : Type*} [NormedRing A] [CompleteSpace A]
    {W S T : Freq→ℝ} (ow : ∀ k, 1≤W k) (ss : ∀ k, 0≤S k) (tt : ∀ k, 0≤T k)
    (weights : ∀ k j, W k≤S j*T (k-j)) {f g : Freq→A}
    (sf : Summable (fun j => S j*‖f j‖)) (sg : Summable (fun j => T j*‖g j‖)) :
    (∀ k, Summable (fun j => ‖f j*g (k-j)‖)) ∧
    Summable (fun k => W k*‖convolution f g k‖) ∧ mass W (convolution f g)≤ mass S f*mass T g := by
  let X := fun j => S j*‖f j‖
  let Y := fun j => T j*‖g j‖
  let major := fun p : Freq×Freq => X p.2*Y (p.1-p.2)
  have nonneg (k : Freq) := (zero_le_one.trans (ow k))
  have prod := sf.mul_of_nonneg sg (fun j => mul_nonneg (ss j) (norm_nonneg _))
    (fun j => mul_nonneg (tt j) (norm_nonneg _))
  have total : Summable major := summandIndices.summable_iff.mpr prod
  have bound (k j : Freq) : W k*‖f j*g (k-j)‖≤ major (k,j) := by
    calc W k*‖f j*g (k-j)‖ ≤ W k*(‖f j‖*‖g (k-j)‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le ..) (nonneg k)
         _ ≤ (S j*T (k-j))*(‖f j‖*‖g (k-j)‖) :=
           mul_le_mul_of_nonneg_right (weights k j) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
         _ = _ := by dsimp [major,X,Y]; ring
  have absSum (k : Freq) : Summable (fun j => ‖f j*g (k-j)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j =>
      (le_mul_of_one_le_left (norm_nonneg _) (ow k)).trans (bound k j)) (total.prod_factor k)
  have row (k : Freq) : W k*‖convolution f g k‖≤ ∑' j, major (k,j) := by
    calc W k*‖convolution f g k‖ ≤ W k*(∑' j, ‖f j*g (k-j)‖) :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (absSum k)) (nonneg k)
         _ = ∑' j, W k*‖f j*g (k-j)‖ := ((absSum k).tsum_mul_left _).symm
         _ ≤ _ := ((absSum k).mul_left _).tsum_le_tsum (bound k) (total.prod_factor k)
  have res := Summable.of_nonneg_of_le (fun k => mul_nonneg (nonneg k) (norm_nonneg _)) row total.prod
  refine ⟨absSum,res,?_⟩
  calc mass W (convolution f g) ≤ ∑' k, ∑' j, major (k,j) := res.tsum_le_tsum row total.prod
       _ = ∑' p, major p := total.tsum_prod.symm
       _ = ∑' p : Freq×Freq, X p.1*Y p.2 := summandIndices.tsum_eq (fun p => X p.1*Y p.2)
       _ = mass S f*mass T g := (sf.tsum_mul_tsum sg prod).symm

theorem wiener_product {f g : Freq→ℂ}
    (sf : Summable (fun j => weight j*‖f j‖)) (sg : Summable (fun j => weight j*‖g j‖)) :
    (∀ k, HasSum (fun j => f j*g (k-j)) (convolution f g k)) ∧
    (∀ k, Summable (fun j => ‖f j*g (k-j)‖)) ∧
    Summable (fun k => weight k*‖convolution f g k‖) ∧
    mass weight (convolution f g)≤ mass weight f*mass weight g := by
  obtain ⟨s,h,b⟩ := weighted_convolution weight_one_le (fun j => zero_le_one.trans (weight_one_le j))
    (fun j => zero_le_one.trans (weight_one_le j)) lattice_weight_bound sf sg
  exact ⟨fun k => (s k).of_norm.hasSum,s,h,b⟩

/-- Coordinates on an actual complete complex ℓ¹ space. A Fourier family f
of finite W-mass is represented by the sequence k ↦ W(k) f(k). -/
abbrev FourierL1 := lp (fun _ : Freq => ℂ) 1

def coefficient (W : Freq→ℝ) (x : FourierL1) (k : Freq) : ℂ := x k/(W k:ℂ)

private theorem l1_summable (x : FourierL1) : Summable (fun k => ‖x k‖) := by
  simpa using (lp.memℓp x).summable (by norm_num : 0<(1:ENNReal).toReal)

private theorem norm_l1 (x : FourierL1) : ‖x‖=∑' k, ‖x k‖ := by
  simpa using lp.norm_eq_tsum_rpow (by norm_num : 0<(1:ENNReal).toReal) x

private theorem coefficient_norm {W : Freq→ℝ} (ow : ∀ k, 1≤W k) (x : FourierL1) (k : Freq) :
    W k*‖coefficient W x k‖=‖x k‖ := by
  have pos : 0<W k := zero_lt_one.trans_le (ow k)
  simp only [coefficient,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
  exact mul_div_cancel₀ _ pos.ne'

private theorem coefficient_summable {W : Freq→ℝ} (ow : ∀ k, 1≤W k) (x : FourierL1) :
    Summable (fun k => W k*‖coefficient W x k‖) := by
  simpa only [coefficient_norm ow] using (l1_summable x)

private theorem convolution_row {W : Freq→ℝ} (ow : ∀ k, 1≤W k)
    (sub : ∀ k j, W k≤W j*W (k-j)) (x y : FourierL1) (k : Freq) :
    Summable (fun j => coefficient W x j*coefficient W y (k-j)) :=
  ((weighted_convolution ow (fun j => zero_le_one.trans (ow j)) (fun j => zero_le_one.trans (ow j))
    sub (coefficient_summable ow x) (coefficient_summable ow y)).1 k).of_norm

private def l1Product (W : Freq→ℝ) (ow : ∀ k, 1≤W k)
    (sub : ∀ k j, W k≤W j*W (k-j)) (x y : FourierL1) : FourierL1 :=
  ⟨fun k => (W k:ℂ)*convolution (coefficient W x) (coefficient W y) k,by
    have out := (weighted_convolution ow (fun j => zero_le_one.trans (ow j)) (fun j => zero_le_one.trans (ow j))
      sub (coefficient_summable ow x) (coefficient_summable ow y)).2.1
    apply (memℓp_gen_iff (by norm_num : 0<(1:ENNReal).toReal)).2
    simpa [norm_mul,abs_of_nonneg (zero_le_one.trans (ow _))] using out⟩

private theorem norm_l1Product {W : Freq→ℝ} (ow : ∀ k, 1≤W k) (sub : ∀ k j, W k≤W j*W (k-j))
    (x y : FourierL1) : ‖l1Product W ow sub x y‖≤‖x‖*‖y‖ := by
  have est := (weighted_convolution ow (fun j => zero_le_one.trans (ow j)) (fun j => zero_le_one.trans (ow j))
    sub (coefficient_summable ow x) (coefficient_summable ow y)).2.2
  simp only [mass,coefficient_norm ow] at est
  simp only [norm_l1]
  change (∑' k, ‖(W k:ℂ)*convolution (coefficient W x) (coefficient W y) k‖)≤_
  simpa [norm_mul,abs_of_nonneg (zero_le_one.trans (ow _))] using est

private theorem coeff_add (W : Freq→ℝ) (x y : FourierL1) (k : Freq) :
    coefficient W (x+y) k=coefficient W x k+coefficient W y k := by
  unfold coefficient
  exact add_div .. 

private theorem coeff_smul (W : Freq→ℝ) (z : ℂ) (x : FourierL1) (k : Freq) :
    coefficient W (z • x) k=z*coefficient W x k := by
  change (z*x k)/(W k:ℂ)=z*(x k/(W k:ℂ))
  ring

private def productLinear (W : Freq→ℝ) (ow : ∀ k, 1≤W k)
    (sub : ∀ k j, W k≤W j*W (k-j)) : FourierL1 →ₗ[ℂ] FourierL1 →ₗ[ℂ] FourierL1 := by
  apply LinearMap.mk₂ ℂ (l1Product W ow sub)
  · intro x y z
    apply lp.ext
    funext k
    change (W k:ℂ)*convolution (coefficient W (x+y)) (coefficient W z) k =
      (W k:ℂ)*convolution (coefficient W x) (coefficient W z) k+(W k:ℂ)*convolution (coefficient W y) (coefficient W z) k
    simp only [convolution,coeff_add,add_mul,Summable.tsum_add (convolution_row ow sub x z k)
      (convolution_row ow sub y z k),mul_add]
  · intro t x y
    apply lp.ext
    funext k
    change (W k:ℂ)*convolution (coefficient W (t • x)) (coefficient W y) k =
      t*((W k:ℂ)*convolution (coefficient W x) (coefficient W y) k)
    simp only [convolution,coeff_smul,mul_assoc,tsum_mul_left]
    ring
  · intro x y z
    apply lp.ext
    funext k
    change (W k:ℂ)*convolution (coefficient W x) (coefficient W (y+z)) k =
      (W k:ℂ)*convolution (coefficient W x) (coefficient W y) k+(W k:ℂ)*convolution (coefficient W x) (coefficient W z) k
    simp only [convolution,coeff_add,mul_add,Summable.tsum_add (convolution_row ow sub x y k)
      (convolution_row ow sub x z k)]
  · intro t x y
    apply lp.ext
    funext k
    change (W k:ℂ)*convolution (coefficient W x) (coefficient W (t • y)) k =
      t*((W k:ℂ)*convolution (coefficient W x) (coefficient W y) k)
    simp only [convolution,coeff_smul,mul_left_comm _ t,tsum_mul_left]

def productCLM (W : Freq→ℝ) (ow : ∀ k, 1≤W k)
    (sub : ∀ k j, W k≤W j*W (k-j)) : FourierL1 →L[ℂ] FourierL1 →L[ℂ] FourierL1 :=
  (productLinear W ow sub).mkContinuous₂ 1
    (fun x y => by simpa only [one_mul] using norm_l1Product ow sub x y)

theorem productCLM_norm (W : Freq→ℝ) (ow : ∀ k, 1≤W k) (sub : ∀ k j, W k≤W j*W (k-j)) :
    ‖productCLM W ow sub‖≤1 := LinearMap.mkContinuous₂_norm_le _ zero_le_one _

theorem productCLM_coefficient (W : Freq→ℝ) (ow : ∀ k, 1≤W k) (sub : ∀ k j, W k≤W j*W (k-j))
    (x y : FourierL1) (k : Freq) :
    coefficient W (productCLM W ow sub x y) k =
      ∑' j, coefficient W x j*coefficient W y (k-j) := by
  change (W k:ℂ)*convolution (coefficient W x) (coefficient W y) k/(W k:ℂ)=_
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (ow k)).ne')

private def derivativeMultiplier (i : Fin 3) (k : Freq) : ℂ := Complex.I*(k i:ℂ)/(weight k:ℂ)

private theorem derivative_multiplier_le_one (i : Fin 3) (k : Freq) : ‖derivativeMultiplier i k‖≤1 := by
  have positive : 0<weight k := zero_lt_one.trans_le (weight_one_le k)
  have bound : |(k i:ℝ)|≤weight k := by
    unfold weight length₁
    fin_cases i
    · change |(k 0:ℝ)| ≤ _
      linarith [abs_nonneg (k 0:ℝ),abs_nonneg (k 1:ℝ),abs_nonneg (k 2:ℝ)]
    · change |(k 1:ℝ)| ≤ _
      linarith [abs_nonneg (k 0:ℝ),abs_nonneg (k 1:ℝ),abs_nonneg (k 2:ℝ)]
    · change |(k 2:ℝ)| ≤ _
      linarith [abs_nonneg (k 0:ℝ),abs_nonneg (k 1:ℝ),abs_nonneg (k 2:ℝ)]
  simpa [derivativeMultiplier,norm_div,norm_mul,abs_of_pos positive,div_le_one positive] using bound

private def multiplyL1 (m : Freq→ℂ) (bounded : ∀ k, ‖m k‖≤1) (x : FourierL1) : FourierL1 :=
  ⟨fun k => m k*x k,by
    apply (memℓp_gen_iff (by norm_num : 0<(1:ENNReal).toReal)).2
    simp only [ENNReal.toReal_one,Real.rpow_one]
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (bounded k)) (l1_summable x)⟩

private theorem multiplyL1_norm (m : Freq→ℂ) (bounded : ∀ k, ‖m k‖≤1) (x : FourierL1) :
    ‖multiplyL1 m bounded x‖≤‖x‖ := by
  rw [norm_l1,norm_l1]
  apply (l1_summable (multiplyL1 m bounded x)).tsum_le_tsum _ (l1_summable x)
  intro k
  change ‖m k*x k‖≤‖x k‖
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (bounded k)

private def differentiateLinear (i : Fin 3) : FourierL1 →ₗ[ℂ] FourierL1 where
  toFun := multiplyL1 (derivativeMultiplier i) (derivative_multiplier_le_one i)
  map_add' x y := lp.ext (funext fun k => mul_add (derivativeMultiplier i k) (x k) (y k))
  map_smul' t x := lp.ext (funext fun k => mul_left_comm (derivativeMultiplier i k) t (x k))

/-- From the one-derivative weighted Fourier space (input coordinates W f)
into the unweighted space, the physical Fourier derivative has norm at most one. -/
def derivativeCLM (i : Fin 3) : FourierL1 →L[ℂ] FourierL1 :=
  (differentiateLinear i).mkContinuous 1 (fun x => by
    simpa only [one_mul] using multiplyL1_norm (derivativeMultiplier i) (derivative_multiplier_le_one i) x)

theorem derivativeCLM_norm (i : Fin 3) : ‖derivativeCLM i‖≤1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem derivativeCLM_coefficient (i : Fin 3) (x : FourierL1) (k : Freq) :
    derivativeCLM i x k=Complex.I*(k i:ℂ)*coefficient weight x k := by
  change Complex.I*(k i:ℂ)/(weight k:ℂ)*x k=Complex.I*(k i:ℂ)*(x k/(weight k:ℂ))
  ring

#print axioms lattice_weight_bound
#print axioms weighted_convolution
#print axioms wiener_product
#print axioms productCLM_norm
#print axioms productCLM_coefficient
#print axioms derivativeCLM_norm
#print axioms derivativeCLM_coefficient
end QSR.MagneticWiener
