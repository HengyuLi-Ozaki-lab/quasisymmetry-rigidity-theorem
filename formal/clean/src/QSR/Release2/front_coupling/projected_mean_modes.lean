import QSR.Release2.front_coupling.projected_mean_bound

/-! Recover the mean-free trace and its radial/angular derivatives without
differentiating the velocity. The sole integration step for w is the actual
zero-drift periodic Green operator. -/
noncomputable section
namespace QSR.ProjectedTransport.Data
open QSR.FrontGreen QSR.CircleEnergy Set MeasureTheory Function Filter
open scoped Topology ContDiff
open private radial_der angle_der from QSR.Release2.circle_front_linear.circle_energy
set_option maxHeartbeats 1100000
variable {T : ℝ} (d : Data T)

def amp (ht : 0<T) := Loop.green ht d.a (fun r => deriv d.C r/d.a r) d.sa
  ((contDiff_infty_iff_deriv.mp d.sc).2.div d.sa d.an) d.an ((d.F ht).sub (d.n ht).dr)
def vel (ht : 0<T) := (Loop.scale d.a d.sa (d.amp ht).dt).sub (d.F ht)
def primitive (ht : 0<T) (f : Loop T) :=
  Loop.green ht d.a (fun _ => 0) d.sa contDiff_const d.an f

theorem amp_zero (ht : 0<T) : (d.amp ht).ZeroIntegral := by
  intro r
  exact Loop.green_zero_integral ht _ _ _ _ _ _ r
    (Loop.zeroIntegral_sub (d.both_zero_mean ht).2 (Loop.zeroIntegral_dr ht (d.both_zero_mean ht).1) r)

theorem amp_as_primitive (ht : 0<T) (p : ℝ×ℝ) :
    d.amp ht p=d.primitive ht ((d.vel ht).add (d.F ht)) p := by
  have e : (fun t => d.a p.1*deriv (fun z => d.amp ht (p.1,z)) t-(d.a p.1*0)*d.amp ht (p.1,t)) =
      (fun t => ((d.vel ht).add (d.F ht)) (p.1,t)) := by
    funext t
    rw [(angle_der (d.amp ht).smooth p.1 t).deriv]
    change d.a p.1*(d.amp ht).dt (p.1,t)-(d.a p.1*0)*d.amp ht (p.1,t)=
      (d.a p.1*(d.amp ht).dt (p.1,t)-d.F ht (p.1,t))+d.F ht (p.1,t)
    ring
  have eqn := CircleInverse.angular_left_inverse (b:=0) ht (d.an p.1)
    (g:=fun t => d.amp ht (p.1,t)) ((d.amp ht).smooth.comp (contDiff_const.prodMk contDiff_id))
    ((d.amp ht).period p.1) (d.amp_zero ht p.1) p.2
  rw [e] at eqn
  exact eqn.symm

theorem oscillating (ht : 0<T) (r t : ℝ) :
    d.delta.proj (r,t)=(d.n ht (r,t)+d.G ht (r,t))-d.bs.proj (r,t) := by
  have add := Loop.fiberProj_add (T:=T) _ _ (d.delta.trace_cont r) (d.bs.trace_cont r) t
  change d.eta.proj (r,t)=d.delta.proj (r,t)+d.bs.proj (r,t) at add
  change _=(d.eta.proj (r,t)-d.G ht (r,t)+d.G ht (r,t))-_
  linarith

theorem oscillating_jet (ht : 0<T) {I : Set ℝ} (op : IsOpen I)
    (raw : ∀ r∈I, ∀ t, d.RawAt r t) {r : ℝ} (hr : r∈I) (t : ℝ) :
    d.delta.proj (r,t)=d.C r*d.amp ht (r,t)+d.G ht (r,t)-d.bs.proj (r,t) ∧
    d.delta.proj.dr (r,t)=(deriv d.C r*d.amp ht (r,t)-d.vel ht (r,t))+
      (d.G ht).dr (r,t)-d.bs.proj.dr (r,t) ∧
    d.delta.dt (r,t)=d.C r*((d.vel ht (r,t)+d.F ht (r,t))/d.a r)+
      (d.A₀ (r,t)+deriv d.C r*d.G ht (r,t))/d.a r-d.bs.dt (r,t) := by
  have factor := (d.raw_lift ht op raw r hr t).1
  have vr := (d.raw_lift ht op raw r hr t).2.1
  change d.n ht (r,t)=d.C r*d.amp ht (r,t) at factor
  change (d.n ht).dr (r,t)=deriv d.C r*d.amp ht (r,t)-d.vel ht (r,t) at vr
  have eqr : (fun x => d.delta.proj (x,t))=fun x => d.n ht (x,t)+d.G ht (x,t)-d.bs.proj (x,t) :=
    funext fun x => d.oscillating ht x t
  have eqθ : (fun z => d.delta.proj (r,z))=fun z => d.n ht (r,z)+d.G ht (r,z)-d.bs.proj (r,z) :=
    funext fun z => d.oscillating ht r z
  have rr := ((radial_der d.delta.proj.smooth r t).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => (congrFun eqr x).symm)).unique
      (((radial_der (d.n ht).smooth r t).add (radial_der (d.G ht).smooth r t)).sub
        (radial_der d.bs.proj.smooth r t))
  have tt := ((angle_der d.delta.proj.smooth r t).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => (congrFun eqθ x).symm)).unique
      (((angle_der (d.n ht).smooth r t).add (angle_der (d.G ht).smooth r t)).sub
        (angle_der d.bs.proj.smooth r t))
  change d.delta.proj.dr (r,t)=(d.n ht).dr (r,t)+(d.G ht).dr (r,t)-d.bs.proj.dr (r,t) at rr
  change d.delta.proj.dt (r,t)=(d.n ht).dt (r,t)+(d.G ht).dt (r,t)-d.bs.proj.dt (r,t) at tt
  rw [Loop.proj_dt,Loop.proj_dt] at tt
  have fθ : (d.n ht).dt (r,t)=d.C r*(d.amp ht).dt (r,t) := by
    have near : (fun z => d.n ht (r,z)) =ᶠ[𝓝 t] fun z => d.C r*d.amp ht (r,z) :=
      Filter.Eventually.of_forall fun z => (d.raw_lift ht op raw r hr z).1
    exact (angle_der (d.n ht).smooth r t).unique
      (((angle_der (d.amp ht).smooth r t).const_mul _).congr_of_eventuallyEq near)
  have vθ : (d.amp ht).dt (r,t)=(d.vel ht (r,t)+d.F ht (r,t))/d.a r := by
    apply (eq_div_iff (d.an r)).mpr
    change _=(d.a r*(d.amp ht).dt (r,t)-d.F ht (r,t))+d.F ht (r,t)
    ring
  have gθ : (d.G ht).dt (r,t)=(d.A₀ (r,t)+deriv d.C r*d.G ht (r,t))/d.a r := by
    apply (eq_div_iff (d.an r)).mpr
    linear_combination d.green_equation ht r t
  exact ⟨by rw [d.oscillating ht,factor],by rw [rr,vr],by rw [tt,fθ,vθ,gθ]⟩

end QSR.ProjectedTransport.Data
