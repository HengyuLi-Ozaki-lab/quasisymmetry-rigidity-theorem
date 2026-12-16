import QSR.Release2.circle_front_linear.periodic_flow

/-! Periodization of compact Euclidean magnetic data in a box. The norm on the finite
product is the maximum of the absolute coordinate values, so its balls are open cubes. -/
noncomputable section
namespace QSR.MagneticWiener
open Filter Set Metric
open scoped Topology ContDiff
open private physicalPoint_openQuotient from QSR.Release2.circle_front_linear.smooth_coefficients
open private same_shift from QSR.Release2.circle_front_linear.mean_pullback
attribute [local instance] Real.fact_zero_lt_one

/-- The copying operation only uses a representative in the open cube (-π,π)³, if one exists. -/
private def boxedValue {E : Type*} [Zero E] (f : PhysicalSpace → E) (p : Torus) : E := by
  classical
  exact if h : ∃ y : PhysicalSpace, physicalPoint y=p ∧ ‖y‖<Real.pi then f h.choose else 0

def periodicCopy {E : Type*} [Zero E] (f : PhysicalSpace → E) (x : PhysicalSpace) : E := boxedValue f (physicalPoint x)

private theorem unique_in_box {x y : PhysicalSpace} (hx : ‖x‖<Real.pi) (hy : ‖y‖<Real.pi)
    (same : physicalPoint x=physicalPoint y) : x=y := by
  have inside {v : PhysicalSpace} (h : ‖v‖<Real.pi) (i : Fin 3) :
      v i/(2*Real.pi) ∈ Ico (-(1/2:ℝ)) (-(1/2:ℝ)+1) := by
    have b : |v i|<Real.pi := (norm_le_pi_norm v i).trans_lt h
    constructor
    · rw [le_div_iff₀ (by positivity)]
      linarith [(abs_lt.mp b).1]
    · rw [div_lt_iff₀ (by positivity)]
      linarith [(abs_lt.mp b).2]
  funext i
  exact (div_left_inj' (by positivity : 2*Real.pi≠0)).mp
    ((AddCircle.coe_eq_coe_iff_of_mem_Ico (inside hx i) (inside hy i)).mp (congrFun same i))

theorem periodicCopy_periodic {E : Type*} [Zero E] (f : PhysicalSpace → E) : CoverPeriodic (periodicCopy f) := by
  intro x y h
  exact congrArg (boxedValue f) h

theorem periodicCopy_in_box {E : Type*} [Zero E] (f : PhysicalSpace → E) {x : PhysicalSpace} (hx : ‖x‖<Real.pi) :
    periodicCopy f x=f x := by
  have yes : ∃ y : PhysicalSpace, physicalPoint y=physicalPoint x ∧ ‖y‖<Real.pi := ⟨x,rfl,hx⟩
  rw [periodicCopy,boxedValue,dif_pos yes,unique_in_box yes.choose_spec.2 hx yes.choose_spec.1]

/-- All data supported in the smaller cube have the *same* local translation. Where the point
is outside the closed translated supports, both the copy and the original vanish nearby. -/
theorem periodicCopy_local (x : PhysicalSpace) : ∃ a : PhysicalSpace,
    ∀ {E : Type} [Zero E] (f : PhysicalSpace → E) (_ : ∀ y, Real.pi/2<‖y‖ → f y=0),
      periodicCopy f =ᶠ[𝓝 x] fun y => f (y+a) := by
  let K := physicalPoint '' closedBall (0:PhysicalSpace) (Real.pi/2)
  have closed : IsClosed K := ((isCompact_closedBall _ _).image physicalPoint_openQuotient.continuous).isClosed
  by_cases h : physicalPoint x∈K
  · obtain ⟨z,hz,he⟩ := h
    have inz : ‖z‖<Real.pi := by
      have : ‖z‖≤Real.pi/2 := by simpa using hz
      linarith [Real.pi_pos]
    refine ⟨z-x,fun {E} _ f _ => ?_⟩
    have nb : ∀ᶠ y in 𝓝 x, ‖y+(z-x)‖<Real.pi :=
      (continuous_id.add continuous_const).continuousAt.norm.eventually_lt continuousAt_const
        (by simpa using inz)
    filter_upwards [nb] with y hy
    exact ((periodicCopy_periodic f _ _ (same_shift he.symm y)).symm).trans (periodicCopy_in_box f hy)
  · refine ⟨0,fun {E} _ f outside => ?_⟩
    have nb : ∀ᶠ y in 𝓝 x, physicalPoint y∉K :=
      physicalPoint_openQuotient.continuous.continuousAt.preimage_mem_nhds (closed.isOpen_compl.mem_nhds h)
    filter_upwards [nb] with y hy
    have out (z : PhysicalSpace) (he : physicalPoint z=physicalPoint y) : f z=0 := by
      apply outside
      by_contra! b
      exact hy ⟨z,by simpa using b,he⟩
    rw [add_zero,out y rfl,periodicCopy,boxedValue]
    split_ifs with possible
    · exact out _ possible.choose_spec.1
    · rfl

/-- The local formula includes smoothness across the seams of the period box. -/
theorem periodicCopy_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : PhysicalSpace → E} (sf : ContDiff ℝ ∞ f) (out : ∀ y, Real.pi/2<‖y‖ → f y=0) :
    ContDiff ℝ ∞ (periodicCopy f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨a,localCopy⟩ := periodicCopy_local x
  exact (sf.comp (contDiff_id.add contDiff_const)).contDiffAt.congr_of_eventuallyEq (localCopy f out)

/-- The physical spatial equations needed by the periodic-field theorem, before choosing a flow. -/
structure MagneticFieldLaws (B J : PhysicalSpace → PhysicalSpace) (f : PhysicalSpace → ℝ) : Prop where
  sB : ContDiff ℝ ∞ B
  sJ : ContDiff ℝ ∞ J
  sf : ContDiff ℝ ∞ f
  divB (x : PhysicalSpace) : physicalDivergence B x=0
  divY (x : PhysicalSpace) : physicalDivergence (fun y => f y • B y) x=0
  curlB (x : PhysicalSpace) : physicalCurl B x=J x
  comm (x : PhysicalSpace) : fderiv ℝ J x (f x • B x)=fderiv ℝ (fun y => f y • B y) x (J x)
  advected (x : PhysicalSpace) : fderiv ℝ f x (f x • B x)=0

private theorem translated_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : PhysicalSpace → E} {x a : PhysicalSpace} (sf : Differentiable ℝ f)
    (eqn : g =ᶠ[𝓝 x] fun z => f (z+a)) : fderiv ℝ g x=fderiv ℝ f (x+a) := by
  rw [eqn.fderiv_eq]
  exact ((sf (x+a)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const a)).fderiv

theorem periodicCopy_laws {B J : PhysicalSpace → PhysicalSpace} {f : PhysicalSpace → ℝ}
    (h : MagneticFieldLaws B J f)
    (bo : ∀ x, Real.pi/2<‖x‖ → B x=0) (jo : ∀ x, Real.pi/2<‖x‖ → J x=0)
    (fo : ∀ x, Real.pi/2<‖x‖ → f x=0) :
    MagneticFieldLaws (periodicCopy B) (periodicCopy J) (periodicCopy f) := by
  constructor
  · exact periodicCopy_smooth h.sB bo
  · exact periodicCopy_smooth h.sJ jo
  · exact periodicCopy_smooth h.sf fo
  all_goals
    intro x
    obtain ⟨a,copy⟩ := periodicCopy_local x
    have jb := translated_jet (h.sB.differentiable (by simp)) (copy B bo)
    have jj := translated_jet (h.sJ.differentiable (by simp)) (copy J jo)
    have jf := translated_jet (h.sf.differentiable (by simp)) (copy f fo)
    have jy := translated_jet ((h.sf.smul h.sB).differentiable (by simp)) ((copy f fo).smul (copy B bo))
    have valB := (copy B bo).self_of_nhds
    have valJ := (copy J jo).self_of_nhds
    have valf := (copy f fo).self_of_nhds
  · simpa only [physicalDivergence,jb] using h.divB (x+a)
  · simpa only [physicalDivergence,jy] using h.divY (x+a)
  · simpa only [physicalCurl,jb,valJ] using h.curlB (x+a)
  · simpa only [jj,jy,valf,valB,valJ] using h.comm (x+a)
  · simpa only [jf,valf,valB] using h.advected (x+a)

/-- The original spatial coordinate at the point z of the normalized torus box. -/
def originalPoint (a : ℝ) (o z : PhysicalSpace) := o+a • z

def pullValue {E : Type*} (a : ℝ) (o : PhysicalSpace) (f : PhysicalSpace → E) : PhysicalSpace → E :=
  fun z => f (originalPoint a o z)

/-- This factor ensures that for a trajectory z=(x-o)/a the original magnetic time is unchanged. -/
def pullVelocity (a : ℝ) (o : PhysicalSpace) (B : PhysicalSpace → PhysicalSpace) : PhysicalSpace → PhysicalSpace :=
  fun z => a⁻¹ • B (originalPoint a o z)

private theorem smooth_original (a : ℝ) (o : PhysicalSpace) : ContDiff ℝ ∞ (originalPoint a o) :=
  contDiff_const.add (contDiff_const.smul contDiff_id)

private theorem pullValue_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (o : PhysicalSpace) {f : PhysicalSpace → E} (df : Differentiable ℝ f) (x v : PhysicalSpace) :
    fderiv ℝ (pullValue a o f) x v=a • fderiv ℝ f (originalPoint a o x) v := by
  have de := (df (originalPoint a o x)).hasFDerivAt.comp x
    ((hasFDerivAt_const o x).add ((hasFDerivAt_id x).const_smul a))
  change fderiv ℝ (f ∘ originalPoint a o) x v=_
  exact (DFunLike.congr_fun de.fderiv v).trans (by simp)

private theorem pullVelocity_derivative (a : ℝ) (ha : a≠0) (o : PhysicalSpace)
    {B : PhysicalSpace → PhysicalSpace} (dB : Differentiable ℝ B) (x v : PhysicalSpace) :
    fderiv ℝ (pullVelocity a o B) x v=fderiv ℝ B (originalPoint a o x) v := by
  have diff : DifferentiableAt ℝ (pullValue a o B) x := (dB.comp ((smooth_original a o).differentiable (by simp))) x
  have eqn := (diff.hasFDerivAt.const_smul a⁻¹).fderiv
  change fderiv ℝ (fun z => a⁻¹ • pullValue a o B z) x v=_
  rw [eqn]
  simp [pullValue_derivative a o dB,smul_smul,ha]

private theorem scaled_generator (a : ℝ) (o : PhysicalSpace) (f : PhysicalSpace → ℝ) (B : PhysicalSpace → PhysicalSpace) :
    (fun z => pullValue a o f z • pullVelocity a o B z)=pullVelocity a o (fun y => f y • B y) := by
  funext z
  exact smul_comm (f (originalPoint a o z)) a⁻¹ (B _)

/-- Under z=(x-o)/a the field acquires the factor 1/a, its physical curl acquires factor 1. -/
theorem rescaled_magnetic_laws {B J : PhysicalSpace → PhysicalSpace} {f : PhysicalSpace → ℝ}
    (h : MagneticFieldLaws B J f) (a : ℝ) (ha : a≠0) (o : PhysicalSpace) :
    MagneticFieldLaws (pullVelocity a o B) (pullValue a o J) (pullValue a o f) := by
  have B' := h.sB.differentiable (by simp)
  have Y' := (h.sf.smul h.sB).differentiable (by simp)
  have J' := h.sJ.differentiable (by simp)
  have f' := h.sf.differentiable (by simp)
  constructor
  · exact contDiff_const.smul (h.sB.comp (smooth_original a o))
  · exact h.sJ.comp (smooth_original a o)
  · exact h.sf.comp (smooth_original a o)
  · intro x
    simpa only [physicalDivergence,pullVelocity_derivative a ha o B'] using h.divB (originalPoint a o x)
  · intro x
    rw [scaled_generator]
    simpa only [physicalDivergence,pullVelocity_derivative a ha o Y'] using h.divY (originalPoint a o x)
  · intro x
    simpa only [physicalCurl,pullVelocity_derivative a ha o B',pullValue] using h.curlB (originalPoint a o x)
  · intro x
    rw [scaled_generator,pullVelocity_derivative a ha o Y',pullValue_derivative a o J']
    change a • fderiv ℝ J _ (f _ • a⁻¹ • B _) = _
    rw [smul_comm (f _) a⁻¹,map_smul,smul_smul,mul_inv_cancel₀ ha,one_smul]
    exact h.comm _
  · intro x
    rw [pullValue_derivative a o f']
    change a • fderiv ℝ f _ (f _ • a⁻¹ • B _) = _
    rw [smul_comm (f _) a⁻¹,map_smul,smul_smul,mul_inv_cancel₀ ha,one_smul,h.advected]

/-- A normalized period box placed about the original point o, with a common conformal scale
and no reparametrization of time. All three local equalities hold on the open central box. -/
structure MagneticBoxCopy (B J : PhysicalSpace → PhysicalSpace) (f : PhysicalSpace → ℝ) (o : PhysicalSpace) where
  scale : ℝ
  positive : 0<scale
  field : PhysicalSpace → PhysicalSpace
  current : PhysicalSpace → PhysicalSpace
  scalar : PhysicalSpace → ℝ
  laws : MagneticFieldLaws field current scalar
  fieldPeriodic : CoverPeriodic field
  currentPeriodic : CoverPeriodic current
  scalarPeriodic : CoverPeriodic scalar
  core (z : PhysicalSpace) (hz : ‖z‖<Real.pi) :
    field z=scale⁻¹ • B (o+scale • z) ∧ current z=J (o+scale • z) ∧ scalar z=f (o+scale • z)

theorem compact_fields_have_periodic_copy {B J : PhysicalSpace → PhysicalSpace} {f : PhysicalSpace → ℝ}
    (h : MagneticFieldLaws B J f) (bK : HasCompactSupport B) (jK : HasCompactSupport J) (fK : HasCompactSupport f)
    (o : PhysicalSpace) : Nonempty (MagneticBoxCopy B J f o) := by
  let K := (tsupport B ∪ tsupport J) ∪ tsupport f
  have compact : IsCompact K := (bK.union jK).union fK
  obtain ⟨C,bounded⟩ := compact.exists_bound_of_continuousOn (f:=fun y => y-o) (continuous_id.sub continuous_const).continuousOn
  let a := max C 0 + 1
  have ha : 0<a := by dsimp [a]; positivity
  have outside (z : PhysicalSpace) (off : Real.pi/2<‖z‖) : originalPoint a o z∉K := by
    intro hz
    have b := bounded _ hz
    change ‖o+a • z-o‖≤C at b
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ha] at b
    have one : 1<‖z‖ := by linarith [Real.pi_gt_three]
    have bigger := lt_mul_of_one_lt_right ha one
    have ac : C<a := lt_of_le_of_lt (le_max_left C 0) (lt_add_one _)
    linarith
  let B' := pullVelocity a o B
  let J' := pullValue a o J
  let f' := pullValue a o f
  have bo (z : PhysicalSpace) (off : Real.pi/2<‖z‖) : B' z=0 := by
    have bz : B (originalPoint a o z)=0 := by
      by_contra nz
      exact outside z off (Or.inl (Or.inl (subset_tsupport B nz)))
    simp [B',pullVelocity,bz]
  have jo (z : PhysicalSpace) (off : Real.pi/2<‖z‖) : J' z=0 := by
    by_contra nz
    exact outside z off (Or.inl (Or.inr (subset_tsupport J nz)))
  have fo (z : PhysicalSpace) (off : Real.pi/2<‖z‖) : f' z=0 := by
    by_contra nz
    exact outside z off (Or.inr (subset_tsupport f nz))
  exact ⟨⟨a,ha,periodicCopy B',periodicCopy J',periodicCopy f',
    periodicCopy_laws (rescaled_magnetic_laws h a ha.ne' o) bo jo fo,
    periodicCopy_periodic _,periodicCopy_periodic _,periodicCopy_periodic _,
    fun z hz => ⟨periodicCopy_in_box B' hz,periodicCopy_in_box J' hz,periodicCopy_in_box f' hz⟩⟩⟩

namespace MagneticBoxCopy
variable {B J : PhysicalSpace → PhysicalSpace} {f : PhysicalSpace → ℝ} {o : PhysicalSpace}

/-- The only additional datum needed here is the genuine joint smooth flow of the copied generator. -/
def withFlow (c : MagneticBoxCopy B J f o) (η : ℝ × PhysicalSpace → PhysicalSpace)
    (flow : QSR.MagneticFlow.SmoothFlow (fun x => c.scalar x • c.field x) η) : PeriodicFields where
  B := c.field
  J := c.current
  f := c.scalar
  η := η
  flow := flow
  pB := c.fieldPeriodic
  pJ := c.currentPeriodic
  pf := c.scalarPeriodic
  sB := c.laws.sB
  sJ := c.laws.sJ
  sf := c.laws.sf
  divB := c.laws.divB
  divY := c.laws.divY
  curlB := c.laws.curlB
  comm := c.laws.comm
  advected := c.laws.advected

/-- A genuine orbit in original variables inherits analyticity at the anchor from the periodic
magnetic theorem. The scale acts only on space and on velocity, and time itself is unchanged. -/
theorem analytic_original_orbit (c : MagneticBoxCopy B J f o) {η : ℝ × PhysicalSpace → PhysicalSpace}
    (flow : QSR.MagneticFlow.SmoothFlow (fun x => c.scalar x • c.field x) η)
    {γ : ℝ → PhysicalSpace} {t₀ : ℝ} (origin : γ t₀=o) (nonzero : f o≠0)
    (ode : ∀ᶠ t in 𝓝 t₀, HasDerivAt γ (B (γ t)) t) : AnalyticAt ℝ γ t₀ := by
  let z := fun t => c.scale⁻¹ • (γ t-o)
  have az : z t₀=0 := by simp [z,origin]
  have inverse (t : ℝ) : o+c.scale • z t=γ t := by simp [z,smul_smul,c.positive.ne']
  have small : ∀ᶠ t in 𝓝 t₀, ‖z t‖<Real.pi := by
    have d : ContinuousAt z t₀ := continuousAt_const.smul
      (ode.self_of_nhds.continuousAt.sub continuousAt_const)
    exact d.norm.eventually_lt continuousAt_const (by simpa [az] using Real.pi_pos)
  have dz : ∀ᶠ t in 𝓝 t₀, HasDerivAt z (c.field (z t)) t := by
    filter_upwards [small,ode] with t ht hd
    rw [(c.core _ ht).1,inverse]
    exact (hd.sub_const o).const_smul c.scale⁻¹
  have fs : c.scalar (z t₀)≠0 := by
    rw [(c.core _ (by simpa [az] using Real.pi_pos)).2.2,inverse,origin]
    exact nonzero
  have ac := (c.withFlow η flow).orbit_analytic_of_cutoff fs dz
  have along : AnalyticAt ℝ (fun t => o+c.scale • z t) t₀ := (analyticAt_const (v:=o)).add ((analyticAt_const (v:=c.scale)).smul ac)
  simpa only [inverse] using along
end MagneticBoxCopy

#print axioms periodicCopy_periodic
#print axioms periodicCopy_in_box
#print axioms periodicCopy_local
#print axioms periodicCopy_smooth
#print axioms periodicCopy_laws
#print axioms rescaled_magnetic_laws
#print axioms compact_fields_have_periodic_copy
#print axioms MagneticBoxCopy.analytic_original_orbit
end QSR.MagneticWiener
