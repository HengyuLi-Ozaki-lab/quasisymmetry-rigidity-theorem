import QSR.Release2.a3_divergence.divergence_stability_jets

/-! Exact dilation of the fourth-order principal system and its lower jets. -/
noncomputable section
namespace QSR.Divergence
open QSR.LocalJet QSR.ProductPhase QSR.FrontCarleman QSR.FrontCarleman.Smooth Filter Set Metric
open scoped Topology

def rescaleFields (U : VectorField) (y : V) (ρ : ℝ) : VectorField := fun i => rescaleScalar (U i) y ρ

/-- The three physical Cartesian components, with all ordered derivatives through order three. -/
def pointMass3 (f : VectorField) (x : V) :=
  ∑ i, (square (f i) x+gradSq (f i) x+hessSq (f i) x+thirdSq (f i) x)

def pointProduct3 (A : MatrixField) (f : VectorField) (x : V) :=
  ∑ i,(hessianOperator A (lap (f i)) x)^2

def coordinateWord : List (Fin 3) → Smooth → Smooth
  | [],f => f
  | i::is,f => D i (coordinateWord is f)

private theorem D_constant_factor (i : Fin 3) (b : ℝ) (f : Smooth) :
    D i (cn b*f)=cn b*D i f := by
  apply (Smooth.mk.injEq ..).mpr
  funext x
  change D i (cn b*f) x=(cn b*D i f) x
  simp only [D_mul,D_cn,mul_val,cn_val,zero_mul,zero_add]

/-- Every ordered spatial derivative of the actual composition acquires one
radius factor for each derivative. This identity also holds at zero radius. -/
theorem rescale_word (js : List (Fin 3)) (f : Smooth) (y : V) (ρ : ℝ) :
    coordinateWord js (rescaleScalar f y ρ)= cn (ρ^js.length)*rescaleScalar (coordinateWord js f) y ρ := by
  induction js with
  | nil =>
    apply (Smooth.mk.injEq ..).mpr
    funext z
    change rescaleScalar f y ρ z=(cn (ρ^0)*rescaleScalar f y ρ) z
    simp [mul_val,cn_val]
  | cons j js h =>
    rw [coordinateWord,h,D_constant_factor,rescale_derivative]
    apply (Smooth.mk.injEq ..).mpr
    funext z
    change (cn _*(cn ρ*rescaleScalar _ y ρ)) z=(cn _*rescaleScalar (D j (coordinateWord js f)) y ρ) z
    simp only [mul_val,cn_val,List.length_cons,pow_succ,mul_assoc]

private theorem derivative2 (i j : Fin 3) (f : Smooth) (y : V) (ρ : ℝ) (z : V) :
    D i (D j (rescaleScalar f y ρ)) z=ρ^2*D i (D j f) (y+ρ • z) :=
  congrArg (fun a : Smooth => a z) (rescale_word [i,j] f y ρ)
private theorem derivative3 (i j k : Fin 3) (f : Smooth) (y : V) (ρ : ℝ) (z : V) :
    D i (D j (D k (rescaleScalar f y ρ))) z=ρ^3*D i (D j (D k f)) (y+ρ • z) :=
  congrArg (fun a : Smooth => a z) (rescale_word [i,j,k] f y ρ)

/-- The actual Laplacian and non-divergence Hessian factor, composed in that order. -/
theorem rescale_product (A : MatrixField) (f : Smooth) (y : V) (ρ : ℝ) (z : V) :
    hessianOperator (rescaleMatrix A y ρ) (lap (rescaleScalar f y ρ)) z =
      ρ^4*hessianOperator A (lap f) (y+ρ • z) := by
  have e : lap (rescaleScalar f y ρ)=cn (ρ^2)*rescaleScalar (lap f) y ρ := by
    apply (Smooth.mk.injEq ..).mpr
    funext x
    change lap (rescaleScalar f y ρ) x=ρ^2*lap f (y+ρ • x)
    simp only [lap,total_val,derivative2,Finset.mul_sum]
  rw [e]
  simp only [hessianOperator,total_val,mul_val,D_constant_factor,cn_val,derivative2,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  change A i j _*(ρ^2*(ρ^2*_))=ρ^4*(A i j _*_)
  ring

/-- Exact squared scaling for each of the four lower orders. -/
theorem rescale_jet_squares (f : Smooth) (y : V) (ρ : ℝ) (z : V) :
    let u := rescaleScalar f y ρ
    let x := y+ρ • z
    square u z=square f x ∧ gradSq u z=ρ^2*gradSq f x ∧
    hessSq u z=ρ^4*hessSq f x ∧ thirdSq u z=ρ^6*thirdSq f x := by
  dsimp only
  refine ⟨rfl,?_,?_,?_⟩
  · simp only [gradSq,gradProd,total_val,mul_val,rescale_derivative,cn_val,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j _
    change (ρ*D j f _)*(ρ*D j f _)=ρ^2*(D j f _*D j f _)
    ring
  · simp only [hessSq,total_val,square,mul_val,derivative2,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    ring
  · simp only [third_tensor,derivative3,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    ring

/-- After squaring the order-four equation, the excess powers for orders 0,1,2,3
are exactly 8,6,4,2, without any division by the dilation. -/
theorem rescale_mass_graded (U : VectorField) (y : V) (ρ : ℝ) (z : V) :
    let u := rescaleFields U y ρ
    ρ^8*pointMass3 U (y+ρ • z)=
      ∑ i,(ρ^8*square (u i) z+ρ^6*gradSq (u i) z+ρ^4*hessSq (u i) z+ρ^2*thirdSq (u i) z) := by
  simp only [pointMass3,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  obtain ⟨h0,h1,h2,h3⟩ := rescale_jet_squares (U i) y ρ z
  dsimp only [rescaleFields]
  rw [h0,h1,h2,h3]
  ring

private theorem positive_squares (f : Smooth) (z : V) :
    0≤square f z ∧ 0≤gradSq f z ∧ 0≤hessSq f z := by
  refine ⟨mul_self_nonneg _,?_,?_⟩
  · simp only [gradSq,gradProd,total_val,mul_val]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  · simp only [hessSq,total_val,square,mul_val]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- A single physical point estimate implies the small coupled-system estimate
at each reference point mapping to it. -/
theorem dilate_system_at (A : MatrixField) (U : VectorField) (y : V) {ρ H : ℝ} (z : V)
    (hn : 0≤H) (rn : 0≤ρ) (rone : ρ≤1)
    (physical : pointProduct3 A U (y+ρ • z)≤H*pointMass3 U (y+ρ • z)) :
    pointProduct3 (rescaleMatrix A y ρ) (rescaleFields U y ρ) z ≤
      (ρ^2*H)*pointMass3 (rescaleFields U y ρ) z := by
  let u := rescaleFields U y ρ
  have prod : pointProduct3 (rescaleMatrix A y ρ) u z=ρ^8*pointProduct3 A U (y+ρ • z) := by
    simp only [pointProduct3,u,rescaleFields,rescale_product,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _
    ring
  have high (n : ℕ) (h : 2≤n) : ρ^n ≤ ρ^2 := pow_le_pow_of_le_one rn rone h
  have mass : ρ^8*pointMass3 U (y+ρ • z)≤ρ^2*pointMass3 u z := by
    rw [rescale_mass_graded]
    simp only [pointMass3,Finset.mul_sum]
    apply Finset.sum_le_sum;intro i _
    obtain ⟨p0,p1,p2⟩ := positive_squares (u i) z
    change ρ^8*square (u i) z+ρ^6*gradSq (u i) z+ρ^4*hessSq (u i) z+ρ^2*thirdSq (u i) z≤_
    linarith only [mul_le_mul_of_nonneg_right (high 8 (by decide)) p0,
      mul_le_mul_of_nonneg_right (high 6 (by decide)) p1,
      mul_le_mul_of_nonneg_right (high 4 (by decide)) p2]
  change pointProduct3 _ u z≤_
  rw [prod]
  nlinarith only [mul_le_mul_of_nonneg_left physical (pow_nonneg rn 8),mul_le_mul_of_nonneg_left mass hn]

/-- The original neighborhood controls the entire closed reference unit ball,
at all sufficiently small nonnegative scales including the chosen endpoint. -/
theorem dilate_system_unit_ball (A : MatrixField) (U : VectorField) (y : V) {H : ℝ} (hn : 0≤H)
    (physical : ∀ᶠ x in 𝓝 y,pointProduct3 A U x≤H*pointMass3 U x) :
    ∃ r>0, r≤1 ∧ ∀ ρ∈Icc 0 r,∀ z∈closedBall (0:V) 1,
      pointProduct3 (rescaleMatrix A y ρ) (rescaleFields U y ρ) z ≤
        (ρ^2*H)*pointMass3 (rescaleFields U y ρ) z := by
  obtain ⟨a,ap,ball⟩ := Metric.eventually_nhds_iff_ball.mp physical
  let r := min 1 (a/2)
  refine ⟨r,lt_min zero_lt_one (half_pos ap),min_le_left ..,?_⟩
  intro ρ hr z hz
  have d : dist (y+ρ • z) y = ρ*‖z‖ := by rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr.1]
  have nz : ‖z‖≤1 := by simpa only [mem_closedBall,dist_zero_right] using hz
  have sm : ρ≤a/2 := hr.2.trans (min_le_right ..)
  apply dilate_system_at A U y z hn hr.1 (hr.2.trans (min_le_left ..))
  apply ball
  rw [mem_ball,d]
  linarith only [mul_le_mul_of_nonneg_left nz hr.1,sm,ap]

#print axioms rescale_word
#print axioms rescale_product
#print axioms rescale_jet_squares
#print axioms rescale_mass_graded
#print axioms dilate_system_at
#print axioms dilate_system_unit_ball
end QSR.Divergence
