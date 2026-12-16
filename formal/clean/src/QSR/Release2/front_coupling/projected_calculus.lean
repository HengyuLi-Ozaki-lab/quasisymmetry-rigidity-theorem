import QSR.Release2.circle_front_linear.full_circle

/-! Actual circle averages, mean-free projection, and the angular Green inverse
on smooth real cylinders. The first coordinate is magnetic flux; the other
transverse label is held fixed. -/
noncomputable section
namespace QSR.ProjectedTransport
set_option maxHeartbeats 1100000
open QSR.CircleEnergy MeasureTheory Filter Set Function
open scoped ContDiff Topology
open private radial_smooth radial_der angle_der integrate_parameter from QSR.Release2.circle_front_linear.circle_energy
open private angular_smooth periodic_radial from QSR.Release2.circle_front_linear.full_circle
open private smooth_integral from QSR.Release2.circle_front_linear.circle_inverse

structure Loop (T : ℝ) where
  val : Cylinder
  smooth : ContDiff ℝ ∞ val
  period : ∀ r, Periodic (fun t => val (r,t)) T

namespace Loop
variable {T : ℝ}
instance : CoeFun (Loop T) (fun _ => Cylinder) := ⟨val⟩

def sub (f g : Loop T) : Loop T :=
  ⟨fun p => f p-g p,f.smooth.sub g.smooth,fun r => (f.period r).sub (g.period r)⟩

def add (f g : Loop T) : Loop T :=
  ⟨fun p => f p+g p,f.smooth.add g.smooth,fun r => (f.period r).add (g.period r)⟩

def scale (k : ℝ→ℝ) (sk : ContDiff ℝ ∞ k) (f : Loop T) : Loop T :=
  ⟨fun p => k p.1*f p,(sk.comp contDiff_fst).mul f.smooth,fun r t => by simp [f.period r t]⟩

def dr (f : Loop T) : Loop T :=
  ⟨radial f,radial_smooth f.smooth,periodic_radial f.smooth f.period⟩

def dt (f : Loop T) : Loop T :=
  ⟨angle f,angular_smooth f.smooth,by
    intro r t
    have fθ := f.period r
    have e : (fun q => f (r,q+T)) = (fun q => f (r,q)) := funext fθ
    have d := (angle_der f.smooth r (t+T)).comp t ((hasDerivAt_id t).add_const T)
    change HasDerivAt (fun q => f (r,q+T)) (angle f.val (r,t+T)*1) t at d
    rw [e,mul_one] at d
    exact d.unique (angle_der f.smooth r t)⟩

def mean (f : Loop T) (r : ℝ) : ℝ := (∫ t in (0:ℝ)..T, f (r,t))/T

theorem mean_smooth (f : Loop T) : ContDiff ℝ ∞ f.mean :=
  (smooth_integral f.smooth T).div_const T

theorem mean_der (pos : 0<T) (f : Loop T) (r : ℝ) :
    HasDerivAt f.mean (f.dr.mean r) r :=
  (integrate_parameter pos f.smooth.continuous f.dr.smooth.continuous (radial_der f.smooth)).div_const T

def proj (f : Loop T) : Loop T :=
  ⟨fun p => f p-f.mean p.1,f.smooth.sub (f.mean_smooth.comp contDiff_fst),fun r t => by simp [f.period r t]⟩

theorem proj_zero_integral (pos : 0<T) (f : Loop T) (r : ℝ) :
    (∫ t in (0:ℝ)..T, f.proj (r,t))=0 := by
  change (∫ t in (0:ℝ)..T, f (r,t)-f.mean r)=0
  have cf : Continuous (fun t : ℝ => f (r,t)) := f.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  rw [intervalIntegral.integral_sub (cf.intervalIntegrable ..)
    (intervalIntegrable_const), intervalIntegral.integral_const]
  simp [mean,smul_eq_mul]
  field_simp [pos.ne']

theorem proj_dr (pos : 0<T) (f : Loop T) (r t : ℝ) : f.proj.dr (r,t)=f.dr.proj (r,t) :=
  (radial_der f.proj.smooth r t).unique ((radial_der f.smooth r t).sub (mean_der pos f r))

theorem proj_dt (f : Loop T) (r t : ℝ) : f.proj.dt (r,t)=f.dt (r,t) :=
  (angle_der f.proj.smooth r t).unique ((angle_der f.smooth r t).sub_const (f.mean r))

theorem dt_mean (f : Loop T) (r : ℝ) : f.dt.mean r=0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=T)
    (fun t _ => angle_der f.smooth r t)
    ((f.dt.smooth.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable ..)
  have endpt : f (r,T)=f (r,0) := by simpa using f.period r 0
  change (∫ t in (0:ℝ)..T, angle f.val (r,t))/T=0
  rw [h,endpt,sub_self,zero_div]

def green (pos : 0<T) (a b : ℝ→ℝ) (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b)
    (an : ∀ r, a r≠0) (f : Loop T) : Loop T :=
  ⟨fun p => CircleInverse.recover T (a p.1) (b p.1) (fun t => f (p.1,t)) p.2,
    CircleInverse.recover_smooth (a:=a) (b:=b) (g:=f.val) pos sa sb f.smooth an,
    fun r => CircleInverse.periodic_recovery (a:=a r) (b:=b r) (f.period r)⟩

theorem trace_cont (f : Loop T) (r : ℝ) : Continuous (fun t => f (r,t)) :=
  f.smooth.continuous.comp (continuous_const.prodMk continuous_id)

theorem green_zero_integral (pos : 0<T) (a b : ℝ→ℝ) (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b)
    (an : ∀ r, a r≠0) (f : Loop T) (r : ℝ) (hz : (∫ t in (0:ℝ)..T, f (r,t))=0) :
    (∫ t in (0:ℝ)..T, green pos a b sa sb an f (r,t))=0 := by
  let W := CircleInverse.weight (b r)
  have cw : Continuous W := (CircleInverse.weight_smooth.comp
    (f:=fun t : ℝ => (b r,t)) (contDiff_const.prodMk contDiff_id)).continuous
  let H := fun z : ℝ×ℝ => W z.2 * f (r,z.1+z.2)
  have ch : Continuous H := (cw.comp continuous_snd).mul ((f.trace_cont r).comp (continuous_fst.add continuous_snd))
  let μ := volume.restrict (Ioc (0:ℝ) T)
  have hi : Integrable H (μ.prod μ) := by
    rw [show μ.prod μ = (volume.prod volume).restrict ((Ioc 0 T) ×ˢ (Ioc 0 T)) from Measure.prod_restrict ..]
    exact (ch.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have swap : (∫ x in (0:ℝ)..T, ∫ t in (0:ℝ)..T, H (x,t)) =
      ∫ t in (0:ℝ)..T, ∫ x in (0:ℝ)..T, H (x,t) := by
    simp only [intervalIntegral.integral_of_le pos.le]
    exact integral_integral_swap (f:=fun x t => H (x,t)) hi
  have zero (t : ℝ) : (∫ x in (0:ℝ)..T, H (x,t))=0 := by
    change (∫ x in (0:ℝ)..T, W t * f (r,x+t))=0
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_right
      (f:=fun x => f (r,x)),zero_add,add_comm T t,(f.period r).intervalIntegral_add_eq t 0,zero_add,hz,mul_zero]
  change (∫ x in (0:ℝ)..T, (∫ t in (0:ℝ)..T, H (x,t)) / (a r*W T))=0
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const,swap]
  simp [zero]

def fiberProj (T : ℝ) (f : ℝ→ℝ) (t : ℝ) : ℝ := f t-(∫ z in (0:ℝ)..T, f z)/T

theorem fiberProj_sub (f g : ℝ→ℝ) (cf : Continuous f) (cg : Continuous g) (t : ℝ) :
    fiberProj T (fun z => f z-g z) t = fiberProj T f t-fiberProj T g t := by
  simp only [fiberProj,intervalIntegral.integral_sub (cf.intervalIntegrable ..) (cg.intervalIntegrable ..)]
  ring
theorem fiberProj_add (f g : ℝ→ℝ) (cf : Continuous f) (cg : Continuous g) (t : ℝ) :
    fiberProj T (fun z => f z+g z) t = fiberProj T f t+fiberProj T g t := by
  simp only [fiberProj,intervalIntegral.integral_add (cf.intervalIntegrable ..) (cg.intervalIntegrable ..)]
  ring
theorem fiberProj_scale (k : ℝ) (f : ℝ→ℝ) (t : ℝ) :
    fiberProj T (fun z => k*f z) t = k*fiberProj T f t := by
  simp only [fiberProj,intervalIntegral.integral_const_mul]
  ring

theorem fiberProj_dt (f : Loop T) (r t : ℝ) :
    fiberProj T (fun z => f.dt (r,z)) t = f.proj.dt (r,t) := by
  rw [proj_dt]
  change f.dt (r,t)-f.dt.mean r=f.dt (r,t)
  rw [dt_mean,sub_zero]

theorem fiberProj_dr (pos : 0<T) (f : Loop T) (r t : ℝ) :
    fiberProj T (fun z => f.dr (r,z)) t = f.proj.dr (r,t) := (proj_dr pos f r t).symm

theorem dr_add (f g : Loop T) (r t : ℝ) : (f.add g).dr (r,t)=f.dr (r,t)+g.dr (r,t) :=
  (radial_der (f.add g).smooth r t).unique ((radial_der f.smooth r t).add (radial_der g.smooth r t))

theorem dt_add (f g : Loop T) (r t : ℝ) : (f.add g).dt (r,t)=f.dt (r,t)+g.dt (r,t) :=
  (angle_der (f.add g).smooth r t).unique ((angle_der f.smooth r t).add (angle_der g.smooth r t))

theorem dr_sub (f g : Loop T) (r t : ℝ) : (f.sub g).dr (r,t)=f.dr (r,t)-g.dr (r,t) :=
  (radial_der (f.sub g).smooth r t).unique ((radial_der f.smooth r t).sub (radial_der g.smooth r t))

theorem dt_sub (f g : Loop T) (r t : ℝ) : (f.sub g).dt (r,t)=f.dt (r,t)-g.dt (r,t) :=
  (angle_der (f.sub g).smooth r t).unique ((angle_der f.smooth r t).sub (angle_der g.smooth r t))

theorem dt_scale (b : ℝ→ℝ) (sb : ContDiff ℝ ∞ b) (f : Loop T) (r t : ℝ) :
    (scale b sb f).dt (r,t) = b r*f.dt (r,t) :=
  (angle_der (scale b sb f).smooth r t).unique ((angle_der f.smooth r t).const_mul (b r))


def ZeroIntegral (f : Loop T) := ∀ r, (∫ t in (0:ℝ)..T, f (r,t))=0

theorem zeroIntegral_sub {f g : Loop T} (hf : ZeroIntegral f) (hg : ZeroIntegral g) :
    ZeroIntegral (f.sub g) := by
  intro r
  change (∫ t in (0:ℝ)..T, f (r,t)-g (r,t))=0
  rw [intervalIntegral.integral_sub ((f.trace_cont r).intervalIntegrable ..) ((g.trace_cont r).intervalIntegrable ..),hf,hg,sub_zero]

theorem zeroIntegral_dr (pos : 0<T) {f : Loop T} (hf : ZeroIntegral f) : ZeroIntegral f.dr := by
  intro r
  have d := integrate_parameter pos f.smooth.continuous f.dr.smooth.continuous (radial_der f.smooth) (r:=r)
  exact d.unique ((hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq (Eventually.of_forall hf))

end Loop
end QSR.ProjectedTransport
