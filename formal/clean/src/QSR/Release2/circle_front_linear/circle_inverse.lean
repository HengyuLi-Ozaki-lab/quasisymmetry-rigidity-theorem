import QSR.TokamakClock
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

noncomputable section
namespace QSR.CircleInverse
open MeasureTheory Set Function Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1200000

/-- Primitive of the positive integrating factor. -/
def weight (b t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, Real.exp (-b*s)

/-- A translation-invariant inverse on zero-average periodic data. -/
def recover (T a b : ℝ) (g : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (∫ t in (0:ℝ)..T, weight b t * g (θ+t)) / (a*weight b T)

private theorem smooth_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {f : E × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (T : ℝ) :
    ContDiff ℝ ∞ (fun p => ∫ t in (0:ℝ)..T, f (p,t)) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    QSR.Target.tokamak_fixed_interval_integral_smooth isOpen_univ
      (fun _ _ _ _ => hf.contDiffAt) (mem_univ _)

private theorem weight_deriv (b t : ℝ) : HasDerivAt (weight b) (Real.exp (-b*t)) t := by
  have c : Continuous (fun s : ℝ => Real.exp (-b*s)) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable ..)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

theorem weight_positive (b : ℝ) {T : ℝ} (hT : 0<T) : 0 < weight b T :=
  intervalIntegral.intervalIntegral_pos_of_pos
    ((show Continuous (fun s : ℝ => Real.exp (-b*s)) by fun_prop).intervalIntegrable ..)
    (fun _ => Real.exp_pos _) hT

theorem weight_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => weight p.1 p.2) := by
  let f : (ℝ × ℝ) × ℝ → ℝ := fun z => Real.exp (-z.1.1*(z.1.2*z.2))
  have hf : ContDiff ℝ ∞ f := by dsimp [f]; fun_prop
  have eqn (b t : ℝ) : weight b t = t * ∫ s in (0:ℝ)..1, f ((b,t),s) := by
    simpa [weight,f, smul_eq_mul] using
      (intervalIntegral.smul_integral_comp_mul_left (f := fun v : ℝ => Real.exp (-b*v))
        (a := (0:ℝ)) (b := (1:ℝ)) t).symm
  simp_rw [eqn]
  exact contDiff_snd.mul (smooth_integral hf 1)

private theorem weight_identity (b t : ℝ) : Real.exp (-b*t) = 1-b*weight b t := by
  let f (s : ℝ) := Real.exp (-b*s) + b*weight b s
  have d (s : ℝ) : HasDerivAt f 0 s := by
    convert (((hasDerivAt_id s).const_mul (-b)).exp.add ((weight_deriv b s).const_mul b)) using 1
    dsimp [f]
    ring
  have h := is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt) (fun x => (d x).deriv) t 0
  simpa [f, weight] using (eq_sub_of_add_eq (by simpa [f, weight] using h) :
    Real.exp (-b*t) = 1 - b * weight b t)

private theorem integral_parameter {f d : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (pd : ∀ θ t, HasDerivAt (fun x => f (x,t)) (d (θ,t)) θ) (θ T : ℝ) :
    HasDerivAt (fun x => ∫ t in (0:ℝ)..T, f (x,t)) (∫ t in (0:ℝ)..T, d (θ,t)) θ := by
  let L := fun t => (fderiv ℝ f (θ,t)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)
  have cL : Continuous L :=
    ((hf.fderiv_right (m := ∞) (by simp)).continuous.comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  have p := (QSR.Target.clock_integral_partial (a := (0:ℝ)) (b := T) isOpen_univ
    (fun _ _ _ _ => hf.contDiffAt) (mem_univ θ)).hasDerivAt
  change HasDerivAt _ ((∫ t in (0:ℝ)..T, L t) 1) θ at p
  rw [ContinuousLinearMap.intervalIntegral_apply (cL.intervalIntegrable ..)] at p
  have iden (t : ℝ) : L t 1 = d (θ,t) := by
    have comp := ((hf.differentiable (by simp) (θ,t)).hasFDerivAt.comp θ (hasFDerivAt_prodMk_left θ t)).hasDerivAt
    exact comp.unique (pd θ t)
  simpa only [iden] using p

theorem recover_smooth {a b : ℝ → ℝ} {g : ℝ × ℝ → ℝ} {T : ℝ} (ht : 0<T)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hg : ContDiff ℝ ∞ g) (hne : ∀ r, a r ≠ 0) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => recover T (a p.1) (b p.1) (fun θ => g (p.1,θ)) p.2) := by
  let f := fun p : (ℝ × ℝ) × ℝ => weight (b p.1.1) p.2 * g (p.1.1,p.1.2+p.2)
  have wf : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => weight (b p.1.1) p.2) :=
    weight_smooth.comp (f := fun p : (ℝ × ℝ) × ℝ => (b p.1.1,p.2))
      ((hb.comp (contDiff_fst.comp contDiff_fst)).prodMk contDiff_snd)
  have hf : ContDiff ℝ ∞ f := wf.mul (hg.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.1.2+p.2)) (by fun_prop))
  change ContDiff ℝ ∞ (fun p : ℝ × ℝ => (∫ t in (0:ℝ)..T, f (p,t))/(a p.1*weight (b p.1) T))
  exact (smooth_integral hf T).div ((ha.comp contDiff_fst).mul
    (weight_smooth.comp (f := fun p : ℝ × ℝ => (b p.1,T)) ((hb.comp contDiff_fst).prodMk contDiff_const)))
    (fun r => mul_ne_zero (hne _) (weight_positive _ ht).ne')

theorem periodic_recovery {T a b : ℝ} {g : ℝ → ℝ} (h : Periodic g T) :
    Periodic (recover T a b g) T := by
  intro θ
  unfold recover
  simp only [add_right_comm θ T, show ∀ x, g (x+T)=g x from h]

private theorem recover_has_deriv (T a b : ℝ) {g : ℝ → ℝ} (sg : ContDiff ℝ ∞ g) (θ : ℝ) :
    HasDerivAt (recover T a b g) (recover T a b (deriv g) θ) θ := by
  let f : ℝ × ℝ → ℝ := fun p => weight b p.2 * g (p.1+p.2)
  have sw : ContDiff ℝ ∞ (weight b) := weight_smooth.comp (f := fun t : ℝ => (b,t)) (contDiff_const.prodMk contDiff_id)
  have hf : ContDiff ℝ ∞ f := (sw.comp contDiff_snd).mul (sg.comp (contDiff_fst.add contDiff_snd))
  have pd (x t : ℝ) : HasDerivAt (fun y => f (y,t)) (weight b t * deriv g (x+t)) x  := by
    simpa [f] using (((sg.differentiable (by simp) (x+t)).hasDerivAt.comp x
      ((hasDerivAt_id x).add_const t)).const_mul (weight b t))
  have der := (integral_parameter hf (d := fun p => weight b p.2 * deriv g (p.1+p.2))
    pd θ T).div_const (a*weight b T)
  exact der

theorem angular_right_inverse {T a b : ℝ} {g : ℝ → ℝ} (ht : 0<T) (ha : a≠0)
    (sg : ContDiff ℝ ∞ g) (per : Periodic g T) (mean : (∫ t in (0:ℝ)..T, g t)=0) (θ : ℝ) :
    a * deriv (recover T a b g) θ - (a*b) * recover T a b g θ = g θ := by
  have sw : ContDiff ℝ ∞ (weight b) := weight_smooth.comp (f := fun t : ℝ => (b,t)) (contDiff_const.prodMk contDiff_id)
  have sg' : Continuous (deriv g) := by
    simpa only [← fderiv_deriv] using ((sg.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiff_const (c := (1:ℝ)))).continuous
  have ip := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0:ℝ)) (b := T) sw.continuous.continuousOn (sg.continuous.comp (continuous_const.add continuous_id)).continuousOn
    (fun t _ => weight_deriv b t)
    (fun t _ => by simpa using ((sg.differentiable (by simp) (θ+t)).hasDerivAt.comp t ((hasDerivAt_id t).const_add θ)))
    ((show Continuous (fun t : ℝ => Real.exp (-b*t)) by fun_prop).intervalIntegrable ..)
    ((sg'.comp (continuous_const.add continuous_id)).intervalIntegrable ..)
  have shift : (∫ t in (0:ℝ)..T, g (θ+t))=0 := by
    rw [intervalIntegral.integral_comp_add_left, add_zero,
      per.intervalIntegral_add_eq θ 0, zero_add, mean]
  have cw : Continuous (fun t : ℝ => weight b t * g (θ+t)) := sw.continuous.mul (sg.continuous.comp (continuous_const.add continuous_id))
  have byparts : (∫ t in (0:ℝ)..T, Real.exp (-b*t)*g (θ+t)) =
      -b * ∫ t in (0:ℝ)..T, weight b t*g (θ+t) := by
    simp_rw [weight_identity b, sub_mul, one_mul, mul_assoc]
    have cg : Continuous (fun t : ℝ => g (θ+t)) := sg.continuous.comp (continuous_const.add continuous_id)
    rw [intervalIntegral.integral_sub (cg.intervalIntegrable ..)
      (((continuous_const (y := b)).mul cw).intervalIntegrable ..), shift, intervalIntegral.integral_const_mul]
    ring
  simp only [Function.comp_apply, id_eq] at ip
  rw [byparts, per θ, show weight b 0 = 0 by simp [weight]] at ip
  rw [(recover_has_deriv T a b sg θ).deriv]
  unfold recover
  rw [ip]
  field_simp [ha, (weight_positive b ht).ne']
  ring

private theorem recover_linear (T a b c d : ℝ) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (θ : ℝ) :
    recover T a b (fun t => c*f t-d*g t) θ =
    c*recover T a b f θ - d*recover T a b g θ := by
  have cw : Continuous (weight b) := continuous_iff_continuousAt.mpr fun x => (weight_deriv b x).continuousAt
  have cf : Continuous (fun t : ℝ => c*(weight b t*f (θ+t))) :=
    continuous_const.mul (cw.mul (hf.comp (continuous_const.add continuous_id)))
  have cg : Continuous (fun t : ℝ => d*(weight b t*g (θ+t))) :=
    continuous_const.mul (cw.mul (hg.comp (continuous_const.add continuous_id)))
  unfold recover
  simp_rw [show ∀ (k x y : ℝ), k*(c*x-d*y)=c*(k*x)-d*(k*y) by intros; ring]
  rw [intervalIntegral.integral_sub (cf.intervalIntegrable ..) (cg.intervalIntegrable ..),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

theorem angular_left_inverse {T a b : ℝ} {g : ℝ → ℝ} (ht : 0<T) (ha : a≠0)
    (sg : ContDiff ℝ ∞ g) (per : Periodic g T) (mean : (∫ t in (0:ℝ)..T, g t)=0) (θ : ℝ) :
    recover T a b (fun t => a*deriv g t - (a*b)*g t) θ = g θ := by
  have cd : Continuous (deriv g) := by
    simpa only [← fderiv_deriv] using ((sg.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiff_const (c := (1:ℝ)))).continuous
  rw [recover_linear T a b a (a*b) cd sg.continuous, ← (recover_has_deriv T a b sg θ).deriv]
  exact angular_right_inverse ht ha sg per mean θ

/-- Recover the exact factor even on a whole interval where the radial coefficient vanishes.
Here u is the angular slice of n and h is F minus the radial derivative of n. -/
theorem full_angle_factor {T a b C : ℝ} {u h : ℝ → ℝ} (ht : 0<T) (ha : a≠0)
    (su : ContDiff ℝ ∞ u) (per : Periodic u T) (mean : (∫ t in (0:ℝ)..T, u t)=0)
    (eqn : ∀ t, a*deriv u t - (a*b)*u t=C*h t) (θ : ℝ) :
    u θ=C*recover T a b h θ := by
  rw [← angular_left_inverse (b := b) ht ha su per mean θ, funext eqn]
  unfold recover
  simp_rw [mul_left_comm _ C]
  rw [intervalIntegral.integral_const_mul]
  ring

#print axioms weight_positive
#print axioms weight_smooth
#print axioms recover_smooth
#print axioms periodic_recovery
#print axioms angular_right_inverse
#print axioms angular_left_inverse
#print axioms full_angle_factor

end QSR.CircleInverse
