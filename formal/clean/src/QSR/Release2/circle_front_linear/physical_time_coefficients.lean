import QSR.Release2.circle_front_linear.smooth_coefficients

/-! Differentiation of the genuine, weighted Fourier coefficients of smooth
2π-periodic physical fields. Time is a real parameter, unrestricted in size.
All domination for differentiation is local in time. -/
noncomputable section
namespace QSR.MagneticWiener
open UnitAddTorus Complex MeasureTheory Filter Set Metric
open scoped Topology ContDiff
open private physicalPoint_openQuotient factor productFactor weight_le_factor majorant_summable
  mFourierCoeff_bound compact_integrable from QSR.Release2.circle_front_linear.smooth_coefficients
open private character_norm from QSR.Release2.circle_front_linear.wiener_evaluation
attribute [local instance] Real.fact_zero_lt_one
local instance release2_circle_front_linear_physical_time_coefficients_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance release2_circle_front_linear_physical_time_coefficients_2 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance release2_circle_front_linear_physical_time_coefficients_3 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev SpaceTime := ℝ × (Fin 3 → ℝ)
private def project (z : SpaceTime) : ℝ×Torus := (z.1,physicalPoint z.2)

private theorem project_open : IsOpenQuotientMap project :=
  IsOpenQuotientMap.id.prodMap physicalPoint_openQuotient

private theorem project_add (x y : SpaceTime) : project (x+y)=project x+project y := by
  refine Prod.ext rfl ?_
  ext j
  change (((x.2 j+y.2 j)/(2*Real.pi):ℝ):UnitAddCircle)=_
  rw [add_div]
  rfl

private theorem project_zero : project 0=0 := by
  refine Prod.ext rfl ?_
  ext j
  simp [project,physicalPoint]

/-- The sole regularity condition is joint smoothness of the scalar on its
Euclidean covering space; its values live on the actual torus. -/
structure SmoothFamily where
  val : ℝ×Torus → ℂ
  smooth : ContDiff ℝ ∞ (fun z : SpaceTime => val (z.1,physicalPoint z.2))

namespace SmoothFamily
variable (f : SmoothFamily)

theorem continuous_val : Continuous f.val :=
  project_open.isQuotientMap.continuous_iff.mpr f.smooth.continuous

def slice (t : ℝ) : C(Torus,ℂ) :=
  ⟨fun p => f.val (t,p), f.continuous_val.comp (continuous_const.prodMk continuous_id)⟩

theorem slice_smooth (t : ℝ) : PhysicalSmooth (f.slice t) :=
  f.smooth.comp (contDiff_const.prodMk contDiff_id)

private def raw (e : SpaceTime) (p : ℝ×Torus) : ℂ :=
  deriv (fun t : ℝ => f.val (p+project (t • e))) 0

private theorem line_deriv (e x : SpaceTime) (s : ℝ) :
    HasDerivAt (fun t : ℝ => f.val (project (x+t • e)))
      (fderiv ℝ (f.val ∘ project) (x+s • e) e) s :=
  (f.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
    (by simpa using ((hasDerivAt_id s).smul_const e).const_add x)

private theorem raw_lift (e x : SpaceTime) :
    f.raw e (project x)=fderiv ℝ (f.val ∘ project) x e := by
  simpa only [raw,project_add,zero_smul,add_zero] using (f.line_deriv e x 0).deriv

/-- Differentiation is defined by an actual real line in physical space-time. -/
def directional (e : SpaceTime) : SmoothFamily where
  val := f.raw e
  smooth := by
    change ContDiff ℝ ∞ (fun x => f.raw e (project x))
    simp_rw [raw_lift]
    exact (f.smooth.contDiff_fderiv_apply (m:=∞) (by simp)).comp
      (contDiff_id.prodMk (contDiff_const (c:=e)))

private theorem along_partial (e : SpaceTime) (p : ℝ×Torus) (s : ℝ) :
    HasDerivAt (fun t : ℝ => f.val (p+project (t • e)))
      ((f.directional e).val (p+project (s • e))) s := by
  obtain ⟨x,rfl⟩ := project_open.surjective p
  change HasDerivAt _ (f.raw e _) _
  simp_rw [← project_add,raw_lift]
  exact f.line_deriv e x s

def timeDerivative : SmoothFamily := f.directional (1,0)

theorem timeDerivative_actual (p : Torus) (t : ℝ) :
    HasDerivAt (fun s => f.val (s,p)) (f.timeDerivative.val (t,p)) t := by
  have eqn (s : ℝ) : ((0,p):ℝ×Torus)+project (s • ((1,0):SpaceTime))=(s,p) := by
    refine Prod.ext (by simp [project]) ?_
    ext j
    simp [project,physicalPoint]
  simpa only [eqn,timeDerivative] using f.along_partial (1,0) (0,p) t

private def spaceDir (i : Fin 3) : SpaceTime := (0,fun j => if j=i then 1 else 0)

private theorem space_actual (i : Fin 3) (t : ℝ) :
    HasPhysicalPartial i (f.slice t) ((f.directional (spaceDir i)).slice t) := by
  intro x s
  have eqn (r : ℝ) : (t,physicalPoint x)+project (r • spaceDir i)=(t,physicalLine x i r) := by
    rw [show (t,physicalPoint x)=project (t,x) from rfl, ← project_add]
    refine Prod.ext (by simp [project,spaceDir]) ?_
    ext j
    by_cases h : j=i <;> simp [project,physicalPoint,physicalLine,spaceDir,h]
  simpa only [eqn,slice,ContinuousMap.coe_mk] using
    f.along_partial (spaceDir i) (t,physicalPoint x) s

private def sub (f g : SmoothFamily) : SmoothFamily :=
  ⟨fun p => f.val p-g.val p, f.smooth.sub g.smooth⟩

private def filtered (i : Fin 3) : SmoothFamily := f.sub ((f.directional (spaceDir i)).directional (spaceDir i))

private theorem filtered_coeff (i : Fin 3) (t : ℝ) (k : Freq) :
    mFourierCoeff ((f.filtered i).slice t) k=(factor (k i):ℂ)*mFourierCoeff (f.slice t) k := by
  let v := (f.directional (spaceDir i)).directional (spaceDir i)
  change (∫ x : Torus, mFourier (-k) x*((f.slice t) x-(v.slice t) x))=_
  simp_rw [mul_sub]
  change (∫ x : Torus, (mFourier (-k)*f.slice t) x-(mFourier (-k)*v.slice t) x)=_
  rw [integral_sub (compact_integrable (mFourier (-k)*f.slice t))
    (compact_integrable (mFourier (-k)*v.slice t))]
  change mFourierCoeff (f.slice t) k - mFourierCoeff (v.slice t) k=_
  rw [mFourierCoeff_physical_partial ((f.directional (spaceDir i)).space_actual i t),
    mFourierCoeff_physical_partial (f.space_actual i t)]
  simp only [factor,ofReal_add,ofReal_one,ofReal_pow,ofReal_intCast]
  linear_combination -(k i:ℂ)^2*mFourierCoeff (f.slice t) k*Complex.I_sq

private theorem filtered_list (is : List (Fin 3)) :
    ∃ g : SmoothFamily, ∀ t k, mFourierCoeff (g.slice t) k=
      (((is.map (fun i => factor (k i))).prod:ℝ):ℂ)*mFourierCoeff (f.slice t) k := by
  induction is generalizing f with
  | nil => exact ⟨f,by simp⟩
  | cons i is ih =>
    obtain ⟨g,hg⟩ := ih (f.filtered i)
    refine ⟨g,fun t k => ?_⟩
    rw [hg,filtered_coeff]
    simp [mul_comm,mul_left_comm,mul_assoc]

private theorem local_bound (center : ℝ) :
    ∃ M : ℝ, 0≤M ∧ ∀ t ∈ closedBall center 1, ‖f.slice t‖≤M := by
  obtain ⟨M,bound⟩ := ((isCompact_closedBall center 1).prod (isCompact_univ (X:=Torus))).bddAbove_image
    f.continuous_val.norm.continuousOn
  refine ⟨max 0 M,le_max_left _ _,fun t ht => (ContinuousMap.norm_le _ (le_max_left _ _)).mpr ?_⟩
  intro p
  exact (bound ⟨(t,p),⟨ht,mem_univ p⟩,rfl⟩).trans (le_max_right _ _)

/-- On every compact unit time window a common summable majorant bounds
all weighted Fourier coefficients. It is obtained from physical derivatives. -/
theorem locally_summable_majorant (center : ℝ) :
    ∃ u : Freq → ℝ, Summable u ∧ ∀ t ∈ closedBall center 1, ∀ k,
      weight k*‖mFourierCoeff (f.slice t) k‖≤u k := by
  obtain ⟨g,hg⟩ := f.filtered_list [0,0,1,1,2,2]
  obtain ⟨M,_hm,bound⟩ := g.local_bound center
  refine ⟨fun k => (4*M)*(1/productFactor k),majorant_summable.mul_left _,?_⟩
  intro t ht k
  have hp : 0<productFactor k := by dsimp [productFactor,factor]; positivity
  have eqn : mFourierCoeff (g.slice t) k=((productFactor k)^2:ℝ)*mFourierCoeff (f.slice t) k := by
    rw [hg]
    apply congrArg (fun z : ℂ => z*mFourierCoeff (f.slice t) k)
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      productFactor,ofReal_mul,ofReal_pow]
    ring
  have est := (mFourierCoeff_bound (g.slice t) k).trans (bound t ht)
  rw [eqn,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at est
  change _≤(4*M)*(1/productFactor k)
  rw [mul_one_div,le_div_iff₀ hp]
  calc
    _ ≤ (4*productFactor k)*‖mFourierCoeff (f.slice t) k‖*productFactor k := by
      gcongr
      exact weight_le_factor k
    _ = 4*((productFactor k)^2*‖mFourierCoeff (f.slice t) k‖) := by ring
    _ ≤ _ := by linarith
/-- Differentiate the Haar integral of a single Fourier mode in real time. -/
theorem time_coefficient (k : Freq) (t : ℝ) :
    HasDerivAt (fun s => mFourierCoeff (f.slice s) k)
      (mFourierCoeff (f.timeDerivative.slice t) k) t := by
  let χ := mFourier (-k)
  let integrand := fun (s : ℝ) (p : Torus) => χ p*f.val (s,p)
  let diff := fun (s : ℝ) (p : Torus) => χ p*f.timeDerivative.val (s,p)
  obtain ⟨M,_hm,bound⟩ := f.timeDerivative.local_bound t
  have hi (s : ℝ) : Continuous (integrand s) := χ.continuous.mul (f.slice s).continuous
  have hd (s : ℝ) : Continuous (diff s) := χ.continuous.mul (f.timeDerivative.slice s).continuous
  have partial_bound (p : Torus) (s : ℝ) (hs : s ∈ ball t 1) : ‖diff s p‖≤M := by
    simp only [diff,χ,norm_mul,character_norm,one_mul]
    exact ((f.timeDerivative.slice s).norm_coe_le_norm p).trans (bound s (ball_subset_closedBall hs))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume) (F:=integrand) (F':=diff)
    (bound:=fun _ => M) zero_lt_one
    (Eventually.of_forall fun s => (hi s).aestronglyMeasurable)
    (compact_integrable (χ*f.slice t)) (hd t).aestronglyMeasurable
    (ae_of_all _ partial_bound) (integrable_const _)
    (ae_of_all _ fun p s _ => (f.timeDerivative_actual p s).const_mul (χ p))).2

def encoded (t : ℝ) : FourierL1 :=
  encodePhysical (f.slice t) ((f.slice_smooth t).of_le
    (show (12:WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top))

private def atom (k : Freq) (s : ℝ) : FourierL1 := lp.single 1 k ((f.encoded s) k)

private theorem atom_sum (t : ℝ) : HasSum (fun k => f.atom k t) (f.encoded t) :=
  lp.hasSum_single (by norm_num) _

private theorem atom_deriv (k : Freq) (t : ℝ) :
    HasDerivAt (f.atom k) (f.timeDerivative.atom k t) t := by
  let A := lp.singleContinuousLinearMap ℝ (fun _ : Freq => ℂ) 1 k
  exact A.hasFDerivAt.comp_hasDerivAt t ((f.time_coefficient k t).const_mul (weight k:ℂ))

/-- A genuine smooth periodic family differentiates as a path in the weighted
Fourier Banach space. No summability, norm regularity or Fourier identities
are assumed of the path or of its time derivative. -/
theorem encoded_hasDerivAt (t : ℝ) :
    HasDerivAt f.encoded (f.timeDerivative.encoded t) t := by
  obtain ⟨u,su,bound⟩ := f.timeDerivative.locally_summable_majorant t
  have estimate (k : Freq) (s : ℝ) (hs : s ∈ ball t 1) : ‖f.timeDerivative.atom k s‖≤u k := by
    rw [atom,lp.norm_single zero_lt_one]
    change ‖(weight k:ℂ)*mFourierCoeff (f.timeDerivative.slice s) k‖≤u k
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (weight_one_le _))]
    exact bound s (ball_subset_closedBall hs) k
  have mem : t ∈ ball t 1 := mem_ball_self zero_lt_one
  have res := hasDerivAt_tsum_of_isPreconnected su isOpen_ball (convex_ball t (1:ℝ)).isPreconnected
    (fun k s _ => f.atom_deriv k s) estimate mem (f.atom_sum t).summable mem
  simpa only [(f.atom_sum _).tsum_eq,(f.timeDerivative.atom_sum _).tsum_eq] using res

theorem encoded_contDiff_one : ContDiff ℝ 1 f.encoded := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t => (f.encoded_hasDerivAt t).differentiableAt,?_⟩
  have eqn : deriv f.encoded=f.timeDerivative.encoded := funext fun t => (f.encoded_hasDerivAt t).deriv
  rw [eqn]
  exact continuous_iff_continuousAt.mpr fun t => (f.timeDerivative.encoded_hasDerivAt t).continuousAt

/-- A flow need only exist and be jointly smooth on a time neighbourhood.
A smooth time cutoff inside that same neighbourhood gives a global family that
agrees at every torus point for all nearby times, with the actual time
derivative and the weighted Banach derivative at the central time. -/
theorem of_local_time {center : ℝ} {U : Set ℝ} (near : U ∈ 𝓝 center)
    (a : ℝ×Torus → ℂ)
    (regular : ContDiffOn ℝ ∞ (fun z : SpaceTime => a (z.1,physicalPoint z.2)) (U×ˢuniv)) :
    ∃ g : SmoothFamily, (∀ᶠ t in 𝓝 center, ∀ p, g.val (t,p)=a (t,p)) ∧
      HasDerivAt g.encoded (g.timeDerivative.encoded center) center ∧
      ∀ p, HasDerivAt (fun s => a (s,p)) (g.timeDerivative.val (center,p)) center := by
  obtain ⟨R,hR,sub⟩ := Metric.mem_nhds_iff.mp near
  let bump : ContDiffBump center := ⟨R/2,R,by positivity,by linarith⟩
  let time := fun t => center+bump t*(t-center)
  have ret_smooth : ContDiff ℝ ∞ time :=
    contDiff_const.add (bump.contDiff.mul (contDiff_id.sub contDiff_const))
  have ret_mem (t : ℝ) : time t ∈ U := by
    apply sub
    by_cases ht : t ∈ ball center R
    · rw [mem_ball,Real.dist_eq] at ht ⊢
      simp only [time,add_sub_cancel_left,abs_mul,abs_of_nonneg bump.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) bump.le_one).trans_lt ht
    · have hz : bump t=0 := bump.zero_of_le_dist (le_of_not_gt (fun h => ht h))
      simpa only [time,hz,zero_mul,add_zero] using mem_ball_self hR
  let g : SmoothFamily := ⟨fun z => a (time z.1,z.2),regular.comp_contDiff
    ((ret_smooth.comp contDiff_fst).prodMk contDiff_snd)
    (fun z => ⟨ret_mem z.1,mem_univ _⟩)⟩
  have same : ∀ᶠ t in 𝓝 center, ∀ p, g.val (t,p)=a (t,p) := by
    filter_upwards [bump.eventuallyEq_one] with t ht
    change bump t=1 at ht
    intro p
    change a (center+bump t*(t-center),p)=a (t,p)
    rw [ht,one_mul,add_sub_cancel]
  refine ⟨g,same,g.encoded_hasDerivAt center,fun p => ?_⟩
  exact (g.timeDerivative_actual p center).congr_of_eventuallyEq
    (same.mono fun _ eqn => (eqn p).symm)

#print axioms of_local_time
#print axioms continuous_val
#print axioms slice_smooth
#print axioms timeDerivative_actual
#print axioms locally_summable_majorant
#print axioms time_coefficient
#print axioms encoded_hasDerivAt
#print axioms encoded_contDiff_one

end SmoothFamily
end QSR.MagneticWiener
