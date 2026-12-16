import QSR.Release2.circle_front_linear.circle_inverse
import QSR.Release2.circle_front_linear.circle_energy

/-! The weighted estimate from a single smooth, real, periodic transport equation. -/
noncomputable section
namespace QSR.FullCircle
set_option maxHeartbeats 380000
open QSR.CircleEnergy MeasureTheory Set Filter Function
open scoped Topology ContDiff
open private radial_smooth radial_der angle_der integrate_parameter from QSR.Release2.circle_front_linear.circle_energy

def sourceData (n F : Cylinder) (p : ℝ×ℝ) : ℝ := F p-radial n p

def amplitude (T : ℝ) (a C : ℝ→ℝ) (n F : Cylinder) (p : ℝ×ℝ) : ℝ :=
  CircleInverse.recover T (a p.1) (deriv C p.1/a p.1) (fun t => sourceData n F (p.1,t)) p.2

def velocity (T : ℝ) (a C : ℝ→ℝ) (n F : Cylinder) (p : ℝ×ℝ) : ℝ :=
  a p.1*angle (amplitude T a C n F) p-F p

def forcing (a : ℝ→ℝ) (v F : Cylinder) (p : ℝ×ℝ) : ℝ :=
  deriv a p.1/a p.1*(v p+F p)-radial F p

private theorem angular_smooth {f : Cylinder} (sf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (angle f) :=
  (sf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

private theorem interchange {f : Cylinder} (sf : ContDiff ℝ ∞ f) (p : ℝ×ℝ) :
    radial (angle f) p=angle (radial f) p := by
  have df := (sf.fderiv_right (m:=∞) (by simp)).differentiable (by simp) p
  have jet (v : ℝ×ℝ) := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p df.hasFDerivAt).fderiv
  change fderiv ℝ (fun x => fderiv ℝ f x (0,1)) p (1,0) =
    fderiv ℝ (fun x => fderiv ℝ f x (1,0)) p (0,1)
  rw [show fderiv ℝ (fun x => fderiv ℝ f x (0,1)) p=_ from jet (0,1),
      show fderiv ℝ (fun x => fderiv ℝ f x (1,0)) p=_ from jet (1,0)]
  exact (sf.contDiffAt.of_le (m:=2) (by norm_cast)).isSymmSndFDerivAt (by simp) _ _

private theorem periodic_radial {T : ℝ} {n : Cylinder} (sn : ContDiff ℝ ∞ n)
    (pn : ∀ r, Periodic (fun t => n (r,t)) T) (r : ℝ) :
    Periodic (fun t => radial n (r,t)) T := by
  intro t
  have eqn : (fun s => n (s,t+T))=(fun s => n (s,t)) := funext fun s => pn s t
  exact (radial_der sn r (t+T)).unique (eqn.symm ▸ radial_der sn r t)

theorem lifted_equations {T : ℝ} (hp : 0<T) {U : Set ℝ} (op : IsOpen U)
    {a C : ℝ→ℝ} {n F : Cylinder} (sa : ContDiff ℝ ∞ a) (sc : ContDiff ℝ ∞ C)
    (sn : ContDiff ℝ ∞ n) (sf : ContDiff ℝ ∞ F) (an : ∀ r, a r≠0)
    (pn : ∀ r, Periodic (fun t => n (r,t)) T) (pf : ∀ r, Periodic (fun t => F (r,t)) T)
    (mn : ∀ r∈U, (∫ t in (0:ℝ)..T, n (r,t))=0) (mf : ∀ r∈U, (∫ t in (0:ℝ)..T, F (r,t))=0)
    (pde : ∀ r∈U, ∀ t, C r*radial n (r,t)+a r*angle n (r,t)-deriv C r*n (r,t)=C r*F (r,t)) :
    let w := amplitude T a C n F
    let v := velocity T a C n F
    ContDiff ℝ ∞ w ∧ ContDiff ℝ ∞ v ∧ ContDiff ℝ ∞ (forcing a v F) ∧
      (∀ r, Periodic (fun t => w (r,t)) T) ∧
      ∀ r∈U, ∀ t, n (r,t)=C r*w (r,t) ∧ radial n (r,t)=deriv C r*w (r,t)-v (r,t) ∧
        v (r,t)= -C r*radial w (r,t) ∧
        radial v (r,t)-forcing a v F (r,t)=a r*angle (radial w) (r,t) := by
  let w := amplitude T a C n F
  let v := velocity T a C n F
  let b := fun r => deriv C r/a r
  let g := sourceData n F
  have sb : ContDiff ℝ ∞ b := (contDiff_infty_iff_deriv.mp sc).2.div sa an
  have sg : ContDiff ℝ ∞ g := sf.sub (radial_smooth sn)
  have sw : ContDiff ℝ ∞ w := CircleInverse.recover_smooth (a:=a) (b:=b) (g:=g) (T:=T) hp sa sb sg an
  have sv : ContDiff ℝ ∞ v := ((sa.comp contDiff_fst).mul (angular_smooth sw)).sub sf
  have sE : ContDiff ℝ ∞ (forcing a v F) :=
    ((((contDiff_infty_iff_deriv.mp sa).2.div sa an).comp contDiff_fst).mul (sv.add sf)).sub (radial_smooth sf)
  have pg (r : ℝ) : Periodic (fun t => g (r,t)) T := (pf r).sub (periodic_radial sn pn r)
  have pw (r : ℝ) : Periodic (fun t => w (r,t)) T := CircleInverse.periodic_recovery (a:=a r) (b:=b r) (g:=fun t => g (r,t)) (pg r)
  have tr (f : Cylinder) (h : ContDiff ℝ ∞ f) (r : ℝ) : ContDiff ℝ ∞ (fun t => f (r,t)) :=
    h.comp (contDiff_const.prodMk contDiff_id)
  have coeff (r : ℝ) : a r*b r=deriv C r := mul_div_cancel₀ _ (an r)
  have gmean (r : ℝ) (hr : r∈U) : (∫ t in (0:ℝ)..T, g (r,t))=0 := by
    have d := integrate_parameter (r:=r) hp sn.continuous (radial_smooth sn).continuous (radial_der sn)
    have zero : (fun s => ∫ t in (0:ℝ)..T, n (s,t)) =ᶠ[𝓝 r] (fun _ => 0) := by
      filter_upwards [op.mem_nhds hr] with s hs using mn s hs
    have d0 := d.unique ((hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq zero)
    change (∫ t in (0:ℝ)..T, F (r,t)-radial n (r,t))=0
    rw [intervalIntegral.integral_sub ((tr F sf r).continuous.intervalIntegrable ..)
      ((tr _ (radial_smooth sn) r).continuous.intervalIntegrable ..),mf r hr,d0,sub_zero]
  have factor (r : ℝ) (hr : r∈U) (t : ℝ) : n (r,t)=C r*w (r,t) := by
    apply CircleInverse.full_angle_factor (C:=C r) (u:=fun t => n (r,t)) (b:=b r) (h:=fun t => g (r,t)) hp (an r) (tr n sn r) (pn r) (mn r hr) _ t
    intro θ
    rw [(angle_der sn r θ).deriv,coeff]
    change a r*angle n (r,θ)-deriv C r*n (r,θ)=C r*(F (r,θ)-radial n (r,θ))
    linear_combination pde r hr θ
  refine ⟨sw,sv,sE,pw,?_⟩
  intro r hr t
  have inv := CircleInverse.angular_right_inverse (b:=b r) hp (an r) (tr g sg r) (pg r) (gmean r hr) t
  change a r*deriv (fun θ => w (r,θ)) t-(a r*b r)*w (r,t)=F (r,t)-radial n (r,t) at inv
  rw [(angle_der sw r t).deriv,coeff] at inv
  have dn : radial n (r,t)=deriv C r*w (r,t)-v (r,t) := by
    change radial n (r,t)=deriv C r*w (r,t)-(a r*angle w (r,t)-F (r,t))
    linear_combination inv
  have near : (fun s => n (s,t)) =ᶠ[𝓝 r] (fun s => C s*w (s,t)) := by
    filter_upwards [op.mem_nhds hr] with s hs using factor s hs t
  have prod := (radial_der sn r t).unique
    ((((sc.differentiable (by simp) r).hasDerivAt.mul (radial_der sw r t))).congr_of_eventuallyEq near)
  have vel : v (r,t)= -C r*radial w (r,t) := by linear_combination dn-prod
  refine ⟨factor r hr t,dn,vel,?_⟩
  have dvel := (radial_der sv r t).unique
    ((((sa.differentiable (by simp) r).hasDerivAt.mul (radial_der (angular_smooth sw) r t)).sub (radial_der sf r t)))
  rw [dvel,interchange sw]
  change deriv a r*angle w (r,t)+a r*angle (radial w) (r,t)-radial F (r,t)-
    (deriv a r/a r*(a r*angle w (r,t)-F (r,t)+F (r,t))-radial F (r,t))=_
  field_simp [an r]
  ring

theorem full_circle_weighted {T L R τ q : ℝ} (hp : 0<T) (lr : L≤R) (ht : 0<τ) (hq : 0<q)
    {U : Set ℝ} (op : IsOpen U) (cover : Icc L R ⊆ U)
    {a C : ℝ→ℝ} {n F : Cylinder} (sa : ContDiff ℝ ∞ a) (sc : ContDiff ℝ ∞ C)
    (sn : ContDiff ℝ ∞ n) (sf : ContDiff ℝ ∞ F) (an : ∀ r, a r≠0)
    (pn : ∀ r, Periodic (fun t => n (r,t)) T) (pf : ∀ r, Periodic (fun t => F (r,t)) T)
    (mn : ∀ r∈U, (∫ t in (0:ℝ)..T, n (r,t))=0) (mf : ∀ r∈U, (∫ t in (0:ℝ)..T, F (r,t))=0)
    (pde : ∀ r∈U, ∀ t, C r*radial n (r,t)+a r*angle n (r,t)-deriv C r*n (r,t)=C r*F (r,t))
    {φ δ : ℝ→ℝ} (dφ : ∀ r, HasDerivAt φ (δ r) r) (cδ : Continuous δ) (fall : ∀ r∈Icc L R, δ r≤ -q)
    (left : ∀ t, velocity T a C n F (L,t)=0) (right : ∀ t, velocity T a C n F (R,t)=0) :
    let v := velocity T a C n F
    let E := forcing a v F
    (τ*q)^2*(∫ r in L..R, weight τ φ r*pair T v v r) ≤ ∫ r in L..R, weight τ φ r*pair T E E r := by
  obtain ⟨sw,sv,sE,per,rel⟩ := lifted_equations hp op sa sc sn sf an pn pf mn mf pde
  exact weighted_from_periodic_fields lr hp ht hq sv sE.continuous sw per
    (fun r hr t => (rel r (cover hr) t).2.2.1) (fun r hr t => (rel r (cover hr) t).2.2.2)
    dφ cδ fall left right

#print axioms lifted_equations
#print axioms full_circle_weighted
end QSR.FullCircle
