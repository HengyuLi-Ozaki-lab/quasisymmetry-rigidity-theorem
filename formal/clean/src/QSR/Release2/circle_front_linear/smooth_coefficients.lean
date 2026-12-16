import QSR.Release2.circle_front_linear.wiener_evaluation
import Mathlib

/-! Fourier coefficients of genuine coordinate derivatives on the physical
three-torus. Physical time has period 2π and Haar volume has mass one. -/
noncomputable section
namespace QSR.MagneticWiener
open UnitAddTorus Complex MeasureTheory Filter Set
open scoped Topology ContDiff
open private phase_deriv character_norm from QSR.Release2.circle_front_linear.wiener_evaluation
attribute [local instance] Real.fact_zero_lt_one
local instance release2_circle_front_linear_smooth_coefficients_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance release2_circle_front_linear_smooth_coefficients_2 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance release2_circle_front_linear_smooth_coefficients_3 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Continuous coordinate derivative tested on actual real coordinate curves. -/
def HasPhysicalPartial (i : Fin 3) (f g : C(Torus,ℂ)) : Prop :=
  ∀ (x : Fin 3 → ℝ) (s : ℝ), HasDerivAt (fun t => f (physicalLine x i t))
    (g (physicalLine x i s)) s

private theorem physicalPoint_surjective : Function.Surjective physicalPoint := by
  intro x
  have h (j : Fin 3) : ∃ r : ℝ, (r : UnitAddCircle)=x j :=
    QuotientAddGroup.mk_surjective (x j)
  choose r hr using h
  refine ⟨fun j => r j*(2*Real.pi), ?_⟩
  ext j
  change (((r j*(2*Real.pi))/(2*Real.pi):ℝ):UnitAddCircle)=x j
  rw [mul_div_cancel_right₀ _ (by positivity),hr]

private theorem physicalLine_translate (x : Fin 3→ℝ) (i : Fin 3) (t : ℝ) :
    physicalLine x i t = physicalPoint x + physicalLine 0 i t := by
  ext j
  change (((x j + if j=i then t else 0)/(2*Real.pi):ℝ):UnitAddCircle)=
    ((x j/(2*Real.pi):ℝ):UnitAddCircle)+(((0+if j=i then t else 0)/(2*Real.pi):ℝ):UnitAddCircle)
  rw [zero_add,add_div]
  rfl

private theorem physicalLine_zero (i : Fin 3) : physicalLine 0 i 0=0 := by
  ext j
  simp [physicalLine,physicalPoint]

private theorem compact_integrable (f : C(Torus,ℂ)) : Integrable f :=
  f.continuous.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

/-- The integral of a physical coordinate derivative vanishes, by translating
the entire torus before differentiating. No chart or boundary trace is used. -/
theorem integral_physical_partial {i : Fin 3} {f g : C(Torus,ℂ)} (d : HasPhysicalPartial i f g) :
    (∫ x : Torus, g x)=0 := by
  let shift := fun t => physicalLine 0 i t
  have der (x : Torus) (s : ℝ) : HasDerivAt (fun t => f (x+shift t)) (g (x+shift s)) s := by
    obtain ⟨y,rfl⟩ := physicalPoint_surjective x
    simpa only [physicalLine_translate y,shift] using d y s
  have cont (s : ℝ) : Continuous (fun x : Torus => f (x+shift s)) :=
    f.continuous.comp (continuous_id.add continuous_const)
  have gz : shift 0=0 := physicalLine_zero i
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume)
    (F:=fun t x : _ => f (x+shift t)) (F':=fun t x => g (x+shift t)) (bound:=fun _ => ‖g‖)
    (x₀:=(0:ℝ)) (zero_lt_one : (0:ℝ)<1)
    (Eventually.of_forall fun t => (cont t).aestronglyMeasurable)
    (by simpa only [gz,add_zero] using compact_integrable f)
    (by simpa only [gz,add_zero] using g.continuous.aestronglyMeasurable)
    (ae_of_all _ fun x t _ => g.norm_coe_le_norm (x+shift t))
    (integrable_const _) (ae_of_all _ fun x t _ => der x t)).2
  simp_rw [integral_add_right_eq_self (fun x => f x)] at h
  simpa only [gz,add_zero] using h.unique (hasDerivAt_const (0:ℝ) (∫ x : Torus, f x))

/-- With 2π-periodic physical coordinates, differentiating multiplies the
normalized unit-torus Fourier coefficient by i kⱼ. -/
theorem mFourierCoeff_physical_partial {i : Fin 3} {f g : C(Torus,ℂ)}
    (d : HasPhysicalPartial i f g) (k : Freq) :
    mFourierCoeff g k=I*(k i:ℂ)*mFourierCoeff f k := by
  let c : ℂ := I*(k i:ℂ)
  let χ := mFourier (-k)
  let h : C(Torus,ℂ) := χ*f
  let l : C(Torus,ℂ) := χ*g-ContinuousMap.const Torus c*(χ*f)
  have dh : HasPhysicalPartial i h l := by
    intro x s
    convert (phase_deriv (-k) x i s).mul (d x s) using 1
    simp only [l,χ,c,ContinuousMap.sub_apply,ContinuousMap.mul_apply,
      ContinuousMap.const_apply,Pi.neg_apply,Int.cast_neg]
    ring
  have z := integral_physical_partial dh
  change (∫ x : Torus, (χ*g) x-c*((χ*f) x))=0 at z
  rw [integral_sub (compact_integrable (χ*g)) ((compact_integrable (χ*f)).const_mul c),
    integral_const_mul,sub_eq_zero] at z
  exact z

/-- Smoothness is measured on the ordinary Euclidean covering coordinates. -/
def PhysicalRegular (n : WithTop ℕ∞) (f : C(Torus,ℂ)) : Prop :=
  ContDiff ℝ n (fun x => f (physicalPoint x))

abbrev PhysicalSmooth := PhysicalRegular ∞

private theorem physicalPoint_openQuotient : IsOpenQuotientMap physicalPoint := by
  let scale := Homeomorph.mulRight₀ ((2*Real.pi)⁻¹) (by positivity)
  have scaled : IsOpenQuotientMap (fun t : ℝ => ((t/(2*Real.pi):ℝ):UnitAddCircle)) := by
    simpa only [scale,div_eq_mul_inv,Function.comp_def] using
      (QuotientAddGroup.isOpenQuotientMap_mk (N:=AddSubgroup.zmultiples (1:ℝ))).comp
        scale.isOpenQuotientMap
  exact IsOpenQuotientMap.piMap (fun _ => scaled)

private def realLine (x : Fin 3→ℝ) (i : Fin 3) (t : ℝ) : Fin 3→ℝ :=
  fun j => x j + if j=i then t else 0

private def axisVector (i : Fin 3) (j : Fin 3) : ℝ := if j=i then 1 else 0

private theorem realLine_deriv (x : Fin 3→ℝ) (i : Fin 3) (t : ℝ) :
    HasDerivAt (realLine x i) (axisVector i) t := by
  apply hasDerivAt_pi.mpr
  intro j
  by_cases h : j=i
  · simpa [realLine,axisVector,h] using (hasDerivAt_id t).const_add (x j)
  · simpa [realLine,axisVector,h] using hasDerivAt_const t (x j)

private theorem realLine_zero (x : Fin 3→ℝ) (i : Fin 3) : realLine x i 0=x := by
  ext j
  simp [realLine]

/-- Every real smooth lift has a continuous torus partial with a real smooth lift. -/
theorem physicalRegular_exists_partial {n m : WithTop ℕ∞} {f : C(Torus,ℂ)}
    (smooth : PhysicalRegular n f) (hn : 1≤n) (hm : m+1≤n) (i : Fin 3) :
    ∃ g : C(Torus,ℂ), HasPhysicalPartial i f g ∧ PhysicalRegular m g := by
  let F := fun x => f (physicalPoint x)
  let raw := fun (p : Torus) => deriv (fun t => f (p+physicalLine 0 i t)) 0
  let D := fun x => fderiv ℝ F x (axisVector i)
  have derivLine (x : Fin 3→ℝ) (s : ℝ) : HasDerivAt (fun t => f (physicalLine x i t))
      (D (realLine x i s)) s :=
    ((smooth.differentiable hn _).hasFDerivAt.comp_hasDerivAt s (realLine_deriv x i s))
  have eqn (x : Fin 3→ℝ) : raw (physicalPoint x)=D x := by
    simpa only [raw,physicalLine_translate x,realLine_zero] using (derivLine x 0).deriv
  have hs : ContDiff ℝ m D := (smooth.contDiff_fderiv_apply hm).comp
    (contDiff_id.prodMk (contDiff_const (c:=axisVector i)))
  have cont : Continuous raw := by
    apply physicalPoint_openQuotient.isQuotientMap.continuous_iff.mpr
    simpa only [Function.comp_def,eqn] using hs.continuous
  refine ⟨⟨raw,cont⟩,?_,?_⟩
  · intro x t
    change HasDerivAt (fun s => f (physicalLine x i s)) (raw (physicalPoint (realLine x i t))) t
    rw [eqn]
    exact derivLine x t
  · change ContDiff ℝ m (fun x => raw (physicalPoint x))
    simpa only [eqn] using hs

theorem physicalSmooth_exists_partial {f : C(Torus,ℂ)} (smooth : PhysicalSmooth f) (i : Fin 3) :
    ∃ g : C(Torus,ℂ), HasPhysicalPartial i f g ∧ PhysicalSmooth g :=
  physicalRegular_exists_partial smooth (by simp) (by simp) i

private def factor (z : ℤ) : ℝ := 1+(z:ℝ)^2

private theorem factor_ge_one (z : ℤ) : 1≤factor z := by dsimp [factor]; linarith [sq_nonneg (z:ℝ)]

private theorem mFourierCoeff_bound (f : C(Torus,ℂ)) (k : Freq) : ‖mFourierCoeff f k‖≤‖f‖ := by
  change ‖∫ x : Torus, mFourier (-k) x*f x‖≤‖f‖
  calc
    _ ≤ ∫ x : Torus, ‖mFourier (-k) x*f x‖ := norm_integral_le_integral_norm _
    _ = ∫ x : Torus, ‖f x‖ := by simp only [norm_mul,character_norm,one_mul]
    _ ≤ ∫ _x : Torus, ‖f‖ := integral_mono (compact_integrable f).norm
      (integrable_const _) f.norm_coe_le_norm
    _ = _ := by simp

private theorem filtered_coordinate {m : ℕ} {f : C(Torus,ℂ)}
    (smooth : PhysicalRegular ((m:WithTop ℕ∞)+2) f) (i : Fin 3) :
    ∃ g : C(Torus,ℂ), PhysicalRegular m g ∧ ∀ k : Freq,
      mFourierCoeff g k=(factor (k i):ℂ)*mFourierCoeff f k := by
  have ord1 : (1:WithTop ℕ∞) ≤ m + 1 := by exact_mod_cast (by omega : 1 ≤ m + 1)
  have ord2 : (1:WithTop ℕ∞) ≤ m + 2 := by exact_mod_cast (by omega : 1 ≤ m + 2)
  obtain ⟨u,du,su⟩ := physicalRegular_exists_partial (m:=(m:WithTop ℕ∞)+1) smooth ord2 (by rw [add_assoc]; rfl) i
  obtain ⟨v,dv,sv⟩ := physicalRegular_exists_partial (m:=(m:WithTop ℕ∞)) su ord1 le_rfl i
  have lower : PhysicalRegular m f := smooth.of_le (by exact_mod_cast (by omega : m ≤ m + 2))
  refine ⟨f-v,lower.sub sv,fun k => ?_⟩
  have sub : mFourierCoeff (f-v) k=mFourierCoeff f k-mFourierCoeff v k := by
    change (∫ x : Torus, mFourier (-k) x*(f x-v x))=_
    simp_rw [mul_sub]
    exact integral_sub (compact_integrable (mFourier (-k)*f)) (compact_integrable (mFourier (-k)*v))
  rw [sub,mFourierCoeff_physical_partial dv,mFourierCoeff_physical_partial du]
  simp only [factor,ofReal_add,ofReal_one,ofReal_pow,ofReal_intCast]
  linear_combination -(k i:ℂ)^2*mFourierCoeff f k*Complex.I_sq

private theorem filtered_list (is : List (Fin 3)) {f : C(Torus,ℂ)}
    (smooth : PhysicalRegular (2*is.length : ℕ) f) :
    ∃ g : C(Torus,ℂ), ∀ k : Freq,
      mFourierCoeff g k=(((is.map (fun i => factor (k i))).prod:ℝ):ℂ)*mFourierCoeff f k := by
  induction is generalizing f with
  | nil => exact ⟨f,by simp⟩
  | cons i is ih =>
    have sf : PhysicalRegular (((2*is.length:ℕ):WithTop ℕ∞)+2) f := by
      simpa [Nat.mul_add] using smooth
    obtain ⟨v,sv,hv⟩ := filtered_coordinate (m:=2*is.length) sf i
    obtain ⟨g,hg⟩ := ih sv
    refine ⟨g,fun k => ?_⟩
    rw [hg,hv]
    simp [mul_comm,mul_left_comm,mul_assoc]

private def productFactor (k : Freq) : ℝ := factor (k 0)*factor (k 1)*factor (k 2)

private def triple : Freq ≃ ℤ×ℤ×ℤ where
  toFun k := (k 0,k 1,k 2)
  invFun p := ![p.1,p.2.1,p.2.2]
  left_inv k := by ext i; fin_cases i <;> rfl
  right_inv p := by rfl

private theorem inv_factor_summable : Summable (fun z : ℤ => 1/factor z) := by
  have delta : Summable (fun z : ℤ => if z=0 then (1:ℝ) else 0) :=
    summable_of_ne_finset_zero (s:={0}) (by intro z h; simpa using h)
  have sqsum := (Real.summable_one_div_int_pow (p:=2)).2 (by decide)
  apply Summable.of_nonneg_of_le (fun z => by dsimp [factor]; positivity) _ (delta.add sqsum)
  intro z
  by_cases hz : z=0
  · simp [hz,factor]
  · have nonzero : (z:ℝ)≠0 := by exact_mod_cast hz
    simp only [hz,if_false,zero_add,Pi.add_apply,factor]
    exact one_div_le_one_div_of_le (sq_pos_of_ne_zero nonzero) (by linarith)

private theorem majorant_summable : Summable (fun k : Freq => 1/productFactor k) := by
  let v := fun z : ℤ => 1/factor z
  have pos : 0≤v := fun z => by dsimp [v,factor]; positivity
  have s := inv_factor_summable.mul_of_nonneg inv_factor_summable pos pos
  have s' := inv_factor_summable.mul_of_nonneg s pos (fun p => mul_nonneg (pos p.1) (pos p.2))
  have indexed := triple.summable_iff.mpr s'
  convert indexed using 1
  funext k
  simp [triple,productFactor,one_div,mul_assoc,mul_comm,mul_left_comm]

private theorem weight_le_factor (k : Freq) : weight k≤4*productFactor k := by
  have h (z : ℤ) : |(z:ℝ)|≤factor z := by
    dsimp [factor]
    nlinarith [sq_nonneg (|(z:ℝ)|-1),sq_abs (z:ℝ),abs_nonneg (z:ℝ)]
  have hp := factor_ge_one
  have a : factor (k 0)≤productFactor k := by
    unfold productFactor
    calc _ = factor (k 0)*1*1 := by ring
         _ ≤ _ := by gcongr <;> first | exact hp _ | (unfold factor; positivity)
  have b : factor (k 1)≤productFactor k := by
    unfold productFactor
    calc _ = 1*factor (k 1)*1 := by ring
         _ ≤ _ := by gcongr <;> first | exact hp _ | (unfold factor; positivity)
  have c : factor (k 2)≤productFactor k := by
    unfold productFactor
    calc _ = 1*1*factor (k 2) := by ring
         _ ≤ _ := by gcongr <;> first | exact hp _ | (unfold factor; positivity)
  unfold weight length₁
  linarith [h (k 0),h (k 1),h (k 2),hp (k 0)]

/-- A smooth function on the physical covering space has absolutely summable
Fourier coefficients in W(k)=1+|k|₁. Six coordinate filters use at most twelve
real derivatives, with no analyticity hypothesis. -/
theorem physicalC12_weighted_summable {f : C(Torus,ℂ)} (smooth : PhysicalRegular 12 f) :
    Summable (fun k : Freq => weight k*‖mFourierCoeff f k‖) := by
  obtain ⟨g,calcCoeff⟩ := filtered_list [0,0,1,1,2,2] smooth
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (by linarith [weight_one_le k]) (norm_nonneg _))
    _ (majorant_summable.mul_left (4*‖g‖))
  intro k
  have h0 : 0<factor (k 0) := lt_of_lt_of_le zero_lt_one (factor_ge_one _)
  have h1 : 0<factor (k 1) := lt_of_lt_of_le zero_lt_one (factor_ge_one _)
  have h2 : 0<factor (k 2) := lt_of_lt_of_le zero_lt_one (factor_ge_one _)
  have hp : 0<productFactor k := mul_pos (mul_pos h0 h1) h2
  have eqn : mFourierCoeff g k=((productFactor k)^2:ℝ)*mFourierCoeff f k := by
    rw [calcCoeff]
    apply congrArg (fun z : ℂ => z*mFourierCoeff f k)
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      productFactor,ofReal_mul,ofReal_pow]
    ring
  have est := mFourierCoeff_bound g k
  rw [eqn,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at est
  rw [mul_one_div,le_div_iff₀ hp]
  calc
    _ ≤ (4*productFactor k)*‖mFourierCoeff f k‖*productFactor k := by
      gcongr
      exact weight_le_factor k
    _ = 4*((productFactor k)^2*‖mFourierCoeff f k‖) := by ring
    _ ≤ _ := by linarith

theorem physicalSmooth_weighted_summable {f : C(Torus,ℂ)} (smooth : PhysicalSmooth f) :
    Summable (fun k : Freq => weight k*‖mFourierCoeff f k‖) :=
  physicalC12_weighted_summable (smooth.of_le (show (12:WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top))

/-- The weighted ℓ¹ representation constructed from the physical function. -/
def encodePhysical (f : C(Torus,ℂ)) (hf : PhysicalRegular 12 f) : FourierL1 :=
  ⟨fun k => (weight k:ℂ)*mFourierCoeff f k,by
    apply (memℓp_gen_iff (by norm_num : 0<(1:ENNReal).toReal)).2
    simpa [norm_mul,abs_of_nonneg (zero_le_one.trans (weight_one_le _))] using
      physicalC12_weighted_summable hf⟩

theorem encodePhysical_coefficient (f : C(Torus,ℂ)) (hf : PhysicalRegular 12 f) (k : Freq) :
    coefficient weight (encodePhysical f hf) k=mFourierCoeff f k := by
  change (weight k:ℂ)*mFourierCoeff f k/(weight k:ℂ)=_
  have pos : (0:ℝ)<weight k := zero_lt_one.trans_le (weight_one_le k)
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr pos.ne')

theorem encodePhysical_evaluate (f : C(Torus,ℂ)) (hf : PhysicalRegular 12 f) (p : Torus) :
    evaluateCLM weight weight_one_le p (encodePhysical f hf)=f p :=
  evaluate_true_coefficients weight_one_le _ f (encodePhysical_coefficient f hf) p

theorem encodePhysical_derivative_coefficient {f g : C(Torus,ℂ)} {i : Fin 3}
    (hf : PhysicalRegular 12 f) (d : HasPhysicalPartial i f g) (k : Freq) :
    derivativeCLM i (encodePhysical f hf) k=mFourierCoeff g k := by
  rw [derivativeCLM_coefficient,encodePhysical_coefficient,mFourierCoeff_physical_partial d]

#print axioms encodePhysical_derivative_coefficient
#print axioms integral_physical_partial
#print axioms mFourierCoeff_physical_partial
#print axioms physicalRegular_exists_partial
#print axioms physicalSmooth_exists_partial
#print axioms physicalC12_weighted_summable
#print axioms encodePhysical_coefficient
#print axioms encodePhysical_evaluate
#print axioms physicalSmooth_weighted_summable
end QSR.MagneticWiener
