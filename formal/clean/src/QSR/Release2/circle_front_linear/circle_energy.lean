import Mathlib

/-! Real angular integration and radial cutoff estimate. All integrals use Lebesgue measure. -/
noncomputable section
namespace QSR.CircleEnergy
open Set MeasureTheory Filter Metric
open scoped Topology Interval ContDiff

abbrev Cylinder := ℝ × ℝ → ℝ

def pair (T : ℝ) (f g : Cylinder) (r : ℝ) : ℝ := ∫ t in (0:ℝ)..T, f (r,t)*g (r,t)

def weight (τ : ℝ) (φ : ℝ→ℝ) (r : ℝ) : ℝ := Real.exp (2*τ*φ r)

private theorem trace_cont {f : Cylinder} (hf : Continuous f) (r : ℝ) :
    Continuous (fun t => f (r,t)) := hf.comp (continuous_const.prodMk continuous_id)

private theorem pair_cont {T : ℝ} {f g : Cylinder} (hf : Continuous f) (hg : Continuous g) :
    Continuous (pair T f g) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hf.mul hg) 0 T

private theorem integrate_parameter {T r : ℝ} (hp : 0<T) {f d : Cylinder}
    (hf : Continuous f) (hd : Continuous d)
    (der : ∀ x t, HasDerivAt (fun s => f (s,t)) (d (x,t)) x) :
    HasDerivAt (fun s => ∫ t in (0:ℝ)..T, f (s,t)) (∫ t in (0:ℝ)..T, d (r,t)) r := by
  let μ := volume.restrict (Ioc (0:ℝ) T)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (measure_Ioc_lt_top (μ:=volume)).ne
  obtain ⟨M,bound⟩ := ((isCompact_closedBall r 1).prod (isCompact_Icc (a:=(0:ℝ)) (b:=T))).bddAbove_image
    hd.norm.continuousOn
  have res := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ)
    (F:=fun s t => f (s,t)) (F':=fun s t => d (s,t)) (bound:=fun _ => M)
    (zero_lt_one : (0:ℝ)<1)
    (Eventually.of_forall fun s => (trace_cont hf s).aestronglyMeasurable)
    ((trace_cont hf r).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (trace_cont hd r).aestronglyMeasurable
    ((ae_restrict_mem (μ:=volume) (s:=Ioc (0:ℝ) T) measurableSet_Ioc).mono fun t ht s hsr =>
      bound ⟨(s,t),⟨ball_subset_closedBall hsr,⟨ht.1.le,ht.2⟩⟩,rfl⟩)
    (integrable_const M) (ae_of_all _ fun t s _ => der s t)).2
  simpa only [intervalIntegral.integral_of_le hp.le] using res

theorem angular_flux_derivative {C a t : ℝ} {v vr E z : ℝ→ℝ} {zθ : ℝ}
    (dz : HasDerivAt z zθ t) (vel : v t= -C*z t) (source : vr t-E t=a*zθ) :
    2*v t*(vr t-E t) = -C*a*deriv (fun s => z s^2) t := by
  rw [(dz.pow 2).deriv,vel,source]
  ring

/-- The mixed derivative is the actual angular derivative of z = ∂r w.
Periodicity of z cancels the primitive at both angular endpoints. -/
theorem angular_cancel {T C a : ℝ} {v vr E z zθ : ℝ→ℝ}
    (zder : ∀ t, HasDerivAt z (zθ t) t) (peri : Function.Periodic z T)
    (cv : Continuous v) (cr : Continuous vr) (ce : Continuous E)
    (vel : ∀ t, v t= -C*z t) (source : ∀ t, vr t-E t=a*zθ t) :
    (∫ t in (0:ℝ)..T, v t*(vr t-E t))=0 := by
  let G := fun t => (-C*a/2)*z t^2
  have der (t : ℝ) : HasDerivAt G (v t*(vr t-E t)) t := by
    convert ((zder t).pow 2).const_mul (-C*a/2) using 1
    rw [vel,source]
    ring
  have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=T)
    (fun t _ => der t) ((cv.mul (cr.sub ce)).intervalIntegrable _ _)
  have ends : z T=z 0 := by simpa using peri 0
  simpa only [G,ends,sub_self] using eqn

private theorem pair_deriv {T : ℝ} (hp : 0<T) {v vr : Cylinder}
    (cv : Continuous v) (cr : Continuous vr)
    (der : ∀ r t, HasDerivAt (fun s => v (s,t)) (vr (r,t)) r) (r : ℝ) :
    HasDerivAt (pair T v v) (2*pair T v vr r) r := by
  have d (x t : ℝ) : HasDerivAt (fun s => v (s,t)*v (s,t)) (2*(v (x,t)*vr (x,t))) x := by
    convert (der x t).mul (der x t) using 1
    ring
  have eqn := integrate_parameter (r:=r) hp (cv.mul cv)
    (continuous_const.mul (cv.mul cr)) d
  rw [intervalIntegral.integral_const_mul] at eqn
  exact eqn

private theorem angle_young {T : ℝ} (hp : 0<T) {v E : Cylinder} (cv : Continuous v)
    (ce : Continuous E) (k r : ℝ) :
    2*k*pair T v E r ≤ k^2*pair T v v r + pair T E E r := by
  have h := intervalIntegral.integral_mono_on (μ:=volume) hp.le
    ((continuous_const.mul ((trace_cont cv r).mul (trace_cont ce r))).intervalIntegrable 0 T)
    (((continuous_const.mul ((trace_cont cv r).mul (trace_cont cv r))).add
      ((trace_cont ce r).mul (trace_cont ce r))).intervalIntegrable 0 T)
    (show ∀ t∈Icc (0:ℝ) T, 2*k*(v (r,t)*E (r,t)) ≤
      k^2*(v (r,t)*v (r,t))+E (r,t)*E (r,t) from
      fun t _ => by nlinarith only [sq_nonneg (k*v (r,t)-E (r,t))])
  rw [intervalIntegral.integral_add
    ((continuous_const.mul ((trace_cont cv r).mul (trace_cont cv r))).intervalIntegrable 0 T)
    (((trace_cont ce r).mul (trace_cont ce r)).intervalIntegrable 0 T),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  exact h

/-- Two actual zero radial traces, measured with the same angular pairing and
the same decreasing exponential weight on both sides of the inequality. -/
theorem weighted_transport {L R T τ q : ℝ} (lr : L≤R) (hp : 0<T) (ht : 0<τ) (hq : 0<q)
    {v vr E : Cylinder} (cv : Continuous v) (cr : Continuous vr) (ce : Continuous E)
    (dv : ∀ r t, HasDerivAt (fun s => v (s,t)) (vr (r,t)) r)
    {φ δ : ℝ→ℝ} (dφ : ∀ r, HasDerivAt φ (δ r) r) (cδ : Continuous δ)
    (fall : ∀ r∈Icc L R, δ r≤ -q)
    (left : ∀ t, v (L,t)=0) (right : ∀ t, v (R,t)=0)
    (angular : ∀ r∈Icc L R, (∫ t in (0:ℝ)..T, v (r,t)*(vr (r,t)-E (r,t)))=0) :
    (τ*q)^2*(∫ r in L..R, weight τ φ r*pair T v v r) ≤
      ∫ r in L..R, weight τ φ r*pair T E E r := by
  let k := τ*q
  let W := weight τ φ
  let A := pair T v v
  let P := pair T v vr
  let B := pair T E E
  let D := fun r => 2*τ*δ r*W r*A r+W r*(2*P r)
  have cφ : Continuous φ := continuous_iff_continuousAt.mpr fun x => (dφ x).continuousAt
  have cW : Continuous W := (continuous_const.mul cφ).rexp
  have cA : Continuous A := pair_cont cv cv
  have cP : Continuous P := pair_cont cv cr
  have cB : Continuous B := pair_cont ce ce
  have cD : Continuous D := (((continuous_const.mul cδ).mul cW).mul cA).add (cW.mul (continuous_const.mul cP))
  have deriv (r : ℝ) : HasDerivAt (fun s => W s*A s) (D r) r := by
    have dw := ((dφ r).const_mul (2*τ)).exp
    convert dw.mul (pair_deriv hp cv cr dv r) using 1
    dsimp [D,W,A,P,weight]
    ring
  have zero (r : ℝ) (van : ∀ t, v (r,t)=0) : A r=0 := by simp [A,pair,van]
  have integral_D := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=L) (b:=R)
    (fun r _ => deriv r) (cD.intervalIntegrable L R)
  rw [zero L left,zero R right,mul_zero,mul_zero,sub_self] at integral_D
  have same (r : ℝ) (hr : r∈Icc L R) : P r=pair T v E r := by
    have e := angular r hr
    simp_rw [mul_sub] at e
    rw [intervalIntegral.integral_sub
      (((trace_cont cv r).mul (trace_cont cr r)).intervalIntegrable 0 T)
      (((trace_cont cv r).mul (trace_cont ce r)).intervalIntegrable 0 T)] at e
    exact sub_eq_zero.mp e
  have point (r : ℝ) (hr : r∈Icc L R) : k^2*(W r*A r)+k*D r ≤ W r*B r := by
    have wpos : 0<W r := Real.exp_pos _
    have apos : 0≤A r := intervalIntegral.integral_nonneg hp.le fun t _ => mul_self_nonneg _
    have ypos := mul_le_mul_of_nonneg_left (angle_young hp cv ce k r) wpos.le
    have improve := mul_nonpos_of_nonneg_of_nonpos
      (show 0≤2*k*τ*W r*A r from by positivity) (show δ r+q≤0 by linarith only [fall r hr])
    dsimp [D]
    rw [same r hr]
    dsimp [k,B,A] at *
    nlinarith only [improve,ypos]
  have integral := intervalIntegral.integral_mono_on (μ:=volume) lr
    (((continuous_const.mul (cW.mul cA)).add (continuous_const.mul cD)).intervalIntegrable L R)
    ((cW.mul cB).intervalIntegrable L R) point
  rw [intervalIntegral.integral_add ((continuous_const.mul (cW.mul cA)).intervalIntegrable L R)
    ((continuous_const.mul cD).intervalIntegrable L R),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_D,mul_zero,add_zero] at integral
  exact integral

/-- Apply the full-circle cancellation directly to the radial estimate, including
at radii for which the transport multiplier C vanishes. -/
theorem periodic_weighted_transport {L R T τ q : ℝ} (lr : L≤R) (hp : 0<T) (ht : 0<τ) (hq : 0<q)
    {v vr E z zθ : Cylinder} {C a : ℝ→ℝ}
    (cv : Continuous v) (cr : Continuous vr) (ce : Continuous E)
    (dv : ∀ r t, HasDerivAt (fun s => v (s,t)) (vr (r,t)) r)
    (dz : ∀ r t, HasDerivAt (fun θ => z (r,θ)) (zθ (r,t)) t)
    (per : ∀ r, Function.Periodic (fun t => z (r,t)) T)
    (vel : ∀ r∈Icc L R, ∀ t, v (r,t)= -C r*z (r,t))
    (source : ∀ r∈Icc L R, ∀ t, vr (r,t)-E (r,t)=a r*zθ (r,t))
    {φ δ : ℝ→ℝ} (dφ : ∀ r, HasDerivAt φ (δ r) r) (cδ : Continuous δ)
    (fall : ∀ r∈Icc L R, δ r≤ -q)
    (left : ∀ t, v (L,t)=0) (right : ∀ t, v (R,t)=0) :
    (τ*q)^2*(∫ r in L..R, weight τ φ r*pair T v v r) ≤
      ∫ r in L..R, weight τ φ r*pair T E E r :=
  weighted_transport lr hp ht hq cv cr ce dv dφ cδ fall left right fun r hr =>
    angular_cancel (dz r) (per r) (trace_cont cv r) (trace_cont cr r) (trace_cont ce r)
      (vel r hr) (source r hr)

def radial (f : Cylinder) (x : ℝ×ℝ) : ℝ := fderiv ℝ f x (1,0)
def angle (f : Cylinder) (x : ℝ×ℝ) : ℝ := fderiv ℝ f x (0,1)

private theorem radial_smooth {f : Cylinder} (sm : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (radial f) :=
  (sm.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

private theorem radial_der {f : Cylinder} (sm : ContDiff ℝ ∞ f) (r t : ℝ) :
    HasDerivAt (fun s => f (s,t)) (radial f (r,t)) r :=
  (sm.differentiable (by simp) (r,t)).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id r).prodMk (hasDerivAt_const r t))

private theorem angle_der {f : Cylinder} (sm : ContDiff ℝ ∞ f) (r t : ℝ) :
    HasDerivAt (fun θ => f (r,θ)) (angle f (r,t)) t :=
  (sm.differentiable (by simp) (r,t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t r).prodMk (hasDerivAt_id t))

/-- Consumer using the actual two-variable derivatives of a periodic w. The
periodicity of its radial partial derivative is derived from that of w. -/
theorem weighted_from_periodic_fields {L R T τ q : ℝ} (lr : L≤R) (hp : 0<T)
    (ht : 0<τ) (hq : 0<q) {v E w : Cylinder} {C a : ℝ→ℝ}
    (sv : ContDiff ℝ ∞ v) (ce : Continuous E) (sw : ContDiff ℝ ∞ w)
    (per : ∀ r, Function.Periodic (fun t => w (r,t)) T)
    (vel : ∀ r∈Icc L R, ∀ t, v (r,t)= -C r*radial w (r,t))
    (source : ∀ r∈Icc L R, ∀ t, radial v (r,t)-E (r,t)=a r*angle (radial w) (r,t))
    {φ δ : ℝ→ℝ} (dφ : ∀ r, HasDerivAt φ (δ r) r) (cδ : Continuous δ)
    (fall : ∀ r∈Icc L R, δ r≤ -q)
    (left : ∀ t, v (L,t)=0) (right : ∀ t, v (R,t)=0) :
    (τ*q)^2*(∫ r in L..R, weight τ φ r*pair T v v r) ≤
      ∫ r in L..R, weight τ φ r*pair T E E r := by
  apply periodic_weighted_transport lr hp ht hq sv.continuous (radial_smooth sv).continuous ce
    (radial_der sv) (angle_der (radial_smooth sw)) _ vel source dφ cδ fall left right
  intro r t
  have eqn : (fun s => w (s,t+T))=(fun s => w (s,t)) := funext fun s => per s t
  exact (radial_der sw r (t+T)).unique (eqn.symm ▸ radial_der sw r t)

#print axioms angular_flux_derivative
#print axioms angular_cancel
#print axioms weighted_transport
#print axioms periodic_weighted_transport
#print axioms weighted_from_periodic_fields
end QSR.CircleEnergy
