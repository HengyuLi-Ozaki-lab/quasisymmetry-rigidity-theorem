import QSR.Release2.circle_front_linear.wiener_physical
import QSR.Release2.circle_front_linear.smooth_coefficients
import QSR.Release2.circle_front_linear.mean_pullback

noncomputable section
namespace QSR.MagneticWiener
open UnitAddTorus Complex Filter Set
open scoped Topology ContDiff
open private physicalPoint_openQuotient from QSR.Release2.circle_front_linear.smooth_coefficients
open private multiplyL1 from QSR.Release2.circle_front_linear.wiener_product

/-- Equality on fibres of the 2π-periodic covering. -/
abbrev SpatialPeriodic {E : Type*} (f : PhysicalSpace → E) := CoverPeriodic f

def descend {f : PhysicalSpace → ℂ} (cont : Continuous f) (per : SpatialPeriodic f) : C(Torus,ℂ) :=
  let value := fun p : Torus => f (physicalPoint_onto p).choose
  { toFun := value
    continuous_toFun := by
      apply physicalPoint_openQuotient.isQuotientMap.continuous_iff.mpr
      have eqn : value ∘ physicalPoint=f := funext fun x => per _ _ (physicalPoint_onto _).choose_spec
      rwa [eqn] }

theorem descend_value {f : PhysicalSpace → ℂ} (cont : Continuous f) (per : SpatialPeriodic f) (x : PhysicalSpace) :
    descend cont per (physicalPoint x)=f x := per _ _ (physicalPoint_onto _).choose_spec

theorem descend_regular {f : PhysicalSpace → ℂ} {n : WithTop ℕ∞} (sm : ContDiff ℝ n f) (per : SpatialPeriodic f) :
    PhysicalRegular n (descend sm.continuous per) := by
  simpa only [PhysicalRegular,descend_value] using sm

private theorem inv_weight_bound (k : Freq) : ‖(weight k:ℂ)⁻¹‖≤1 := by
  have h := weight_one_le k
  have p := zero_lt_one.trans_le h
  simp [norm_inv,abs_of_pos p, inv_le_one₀ p,h]

def unweight (x : FourierL1) : FourierL1 := multiplyL1 (fun k => (weight k:ℂ)⁻¹) inv_weight_bound x

theorem unweight_value (x : FourierL1) (p : Torus) : lowValue p (unweight x)=highValue p x := by
  change (∑' k, coefficient (fun _ => 1) (unweight x) k * mFourier k p) =
    ∑' k, coefficient weight x k * mFourier k p
  apply tsum_congr
  intro k
  change (((weight k:ℂ)⁻¹*x k)/(1:ℂ))*_=_
  simp [coefficient,div_eq_mul_inv,mul_comm]

private theorem point_add (x y : PhysicalSpace) : physicalPoint (x+y)=physicalPoint x+physicalPoint y := by
  ext j
  change (((x j+y j)/(2*Real.pi):ℝ) : UnitAddCircle)=_
  rw [add_div]
  rfl

/-- Concrete periodic Euclidean fields, including the given genuine short-time
flow as a global smooth lift. The cutoffs can be supported in one physical box. -/
structure PeriodicFields where
  B : PhysicalSpace → PhysicalSpace
  J : PhysicalSpace → PhysicalSpace
  f : PhysicalSpace → ℝ
  η : ℝ × PhysicalSpace → PhysicalSpace
  sB : ContDiff ℝ ∞ B
  sJ : ContDiff ℝ ∞ J
  sf : ContDiff ℝ ∞ f
  pB : SpatialPeriodic B
  pJ : SpatialPeriodic J
  pf : SpatialPeriodic f
  flow : QSR.MagneticFlow.SmoothFlow (fun x => f x • B x) η
  divB (x : PhysicalSpace) : physicalDivergence B x=0
  divY (x : PhysicalSpace) : physicalDivergence (fun y => f y • B y) x=0
  curlB (x : PhysicalSpace) : physicalCurl B x=J x
  comm (x : PhysicalSpace) : fderiv ℝ J x (f x • B x)=fderiv ℝ (fun y => f y • B y) x (J x)
  advected (x : PhysicalSpace) : fderiv ℝ f x (f x • B x)=0

namespace PeriodicFields
variable (d : PeriodicFields)

theorem periodic_generator : SpatialPeriodic (fun x => d.f x • d.B x) := by
  intro x y h
  dsimp only
  rw [d.pf x y h,d.pB x y h]

theorem shift (t : ℝ) : SpatialPeriodic (fun x => d.η (t,x)-x) := by
  intro x y h
  dsimp only
  have eqn := smooth_flow_respects_lifts d.flow (d.sf.smul d.sB) d.periodic_generator t x y h
  rw [eqn]
  abel

theorem image_fibres (t : ℝ) {x y : PhysicalSpace} (same : physicalPoint x=physicalPoint y) :
    physicalPoint (d.η (t,x))=physicalPoint (d.η (t,y)) := by
  calc physicalPoint (d.η (t,x))=physicalPoint (d.η (t,x)-x)+physicalPoint x := by rw [← point_add,sub_add_cancel]
    _ = physicalPoint (d.η (t,y)-y)+physicalPoint y := by
      have sh : d.η (t,x)-x=d.η (t,y)-y := d.shift t x y same
      rw [sh,same]
    _ = _ := by rw [← point_add,sub_add_cancel]

theorem pushed_current (t : ℝ) (x : PhysicalSpace) :
    physicalCurl d.B (d.η (t,x))=fderiv ℝ (fun y => d.η (t,y)) x (d.J x) := by
  rw [d.curlB]
  exact (QSR.MagneticFlow.push_of_commuting d.flow (d.sf.smul d.sB)
    (d.sJ.differentiable (by simp)) d.comm x t).symm

theorem label_velocity (t : ℝ) (x : PhysicalSpace) :
    HasDerivAt (fun s => d.η (s,x)) (d.f x • d.B (d.η (t,x))) t := by
  have same := QSR.MagneticFlow.frozen_scalar d.flow (d.sf.differentiable (by simp)) d.advected x t
  simpa only [same] using d.flow.ode x t

end PeriodicFields
#print axioms descend_value
#print axioms descend_regular
#print axioms unweight_value
#print axioms PeriodicFields.periodic_generator
#print axioms PeriodicFields.shift
#print axioms PeriodicFields.image_fibres
#print axioms PeriodicFields.pushed_current
#print axioms PeriodicFields.label_velocity
end QSR.MagneticWiener
