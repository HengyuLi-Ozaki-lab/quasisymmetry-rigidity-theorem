import QSR.Release2.base.t1_shifted_mode
import QSR.Release2.base.t1_mode_support
import QSR.Release2.base.t1_projection_strong

/-! Scalar estimate for each actual radial projection, with the physical
Lebesgue half-density and all product-weight shifts. -/
noncomputable section
namespace T1PhysicalMode
open MeasureTheory Set Filter Function
open scoped Topology ContDiff

def h (A t : ℝ) := A*Real.exp (-t)
def K (shift : Bool) (N : ℕ) (A t : ℝ) := ((N:ℝ)+1/4)*t+h A t+
  if shift then Real.log (1+h A t)/2 else 0
def slope (shift : Bool) (N : ℕ) (A t : ℝ) :=
  if shift then T1ShiftedMode.slope N (h A t) else (N:ℝ)+1/4-h A t
def curvature (shift : Bool) (A t : ℝ) :=
  if shift then T1ShiftedMode.curv (h A t) else h A t

theorem weight_derivatives (shift : Bool) (N : ℕ) {A : ℝ} (amp : 0 ≤ A) :
    ContDiff ℝ ∞ (K shift N A) ∧ ∀ t, HasDerivAt (K shift N A) (slope shift N A t) t ∧
      HasDerivAt (slope shift N A) (curvature shift A t) t := by
  have hh : ContDiff ℝ ∞ (h A) := contDiff_const.mul contDiff_id.neg.exp
  have d (t : ℝ) : HasDerivAt (h A) (-h A t) t := by simpa [h] using (hasDerivAt_id t).neg.exp.const_mul A
  have nz (x : ℝ) : 1+h A x ≠ 0 := by have hy : 0 ≤ h A x := mul_nonneg amp (Real.exp_pos _).le; linarith
  cases shift
  · have wk : K false N A = fun t => ((N:ℝ)+1/4)*t+h A t := funext fun t => by simp [K]
    have wp : slope false N A = fun t => ((N:ℝ)+1/4)-h A t := rfl
    have wq : curvature false A = h A := rfl
    rw [wk,wp,wq]
    exact ⟨(contDiff_const.mul contDiff_id).add hh,fun t => ⟨by
      simpa [sub_eq_add_neg] using (((hasDerivAt_id t).const_mul ((N:ℝ)+1/4)).add (d t)),
      by simpa using (d t).const_sub ((N:ℝ)+1/4)⟩⟩
  · refine ⟨((contDiff_const.mul contDiff_id).add hh).add (((contDiff_const.add hh).log nz).div_const 2),?_⟩
    intro t
    exact ⟨T1ShiftedMode.shifted_profile_slope N amp t,(T1ShiftedMode.shifted_derivatives N amp t).1⟩

theorem window_slope (shift : Bool) {N : ℕ} (num : 3 ≤ N) {A R : ℝ} (amp : 0 ≤ A)
    (rp : 0<R) (cap : A*R ≤ (N:ℝ)/2) {t : ℝ} (time : -Real.log R ≤ t) : 1 ≤ slope shift N A t := by
  have rb : Real.exp (-t) ≤ R := (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log rp)
  have hhi : h A t ≤ (N:ℝ)/2 := (mul_le_mul_of_nonneg_left rb amp).trans cap
  have nn : (3:ℝ) ≤ N := by exact_mod_cast num
  have hn : 0 ≤ h A t := mul_nonneg amp (Real.exp_pos _).le
  have frac : h A t/(2*(1+h A t)) ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  cases shift <;> simp only [slope,Bool.false_eq_true,if_false,if_true,T1ShiftedMode.slope] <;> linarith

/-- Conjugate the physical coefficient equation and use the same compact
logarithmic interval for every harmonic degree. The test and its derivative
vanish at both endpoints as a consequence of actual support. -/
theorem full_line_mode (shift : Bool) (N ell : ℕ) {A a : ℝ} (amp : 0 ≤ A)
    {b c : ℝ → ℝ} {D : Set ℝ} (comp : IsCompact D) (inside : D ⊆ Ioi a)
    (outside : ∀ t ∉ D, c t = 0 ∧ b t = 0) (sc : ContDiff ℝ ∞ c)
    (eqn : ∀ t, deriv (deriv c) t = b t+((ell:ℝ)+1/2)^2*c t)
    (large : ∀ t ≥ a, 1 ≤ slope shift N A t) :
    (∫ t, ((1+h A t)*(slope shift N A t)^2/16)*(Real.exp (K shift N A t)*c t)^2) ≤
      ∫ t, (Real.exp (K shift N A t)*b t)^2 := by
  let H := K shift N A
  let p := slope shift N A
  let q := curvature shift A
  let ν : ℝ := (ell:ℝ)+1/2
  let f := fun t => Real.exp (H t)*c t
  have weights := weight_derivatives shift N amp
  have sH : ContDiff ℝ ∞ H := weights.1
  have dc (t : ℝ) := (sc.differentiable (by norm_num) t).hasDerivAt
  have sd := (contDiff_infty_iff_deriv.mp sc).2 
  have ddc (t : ℝ) := (sd.differentiable (by simp) t).hasDerivAt
  have sf : ContDiff ℝ ∞ f := sH.exp.mul sc
  have sf1 := (contDiff_infty_iff_deriv.mp sf).2
  have sf2 : Continuous (deriv (deriv f)) := (contDiff_infty_iff_deriv.mp sf1).2.continuous
  have first : deriv f = fun t => Real.exp (H t)*(p t*c t+deriv c t) := by
    funext t
    have w := (((weights.2 t).1.exp).mul (dc t)).deriv
    change deriv f t = _ at w
    rw [w]; ring
  have act (t : ℝ) : (deriv (deriv f) t - 2*p t*deriv f t+(p t^2-ν^2-q t)*f t) = Real.exp (H t)*b t := by
    have d := (((weights.2 t).1.exp).mul ((((weights.2 t).2.mul (dc t)).add (ddc t)))).deriv
    rw [first]
    change deriv (fun t => Real.exp (H t)*(p t*c t+deriv c t)) t = _ at d
    rw [d,eqn]
    dsimp only [f,p,q,H,ν]
    ring
  obtain ⟨top,ub⟩ := comp.bddAbove
  let d := max a top+1
  have ab : a < d := (le_max_left a top).trans_lt (lt_add_one _)
  have window : D ⊆ Ioo a d := fun t ht => ⟨inside ht,(ub ht).trans_lt ((le_max_right a top).trans_lt (lt_add_one _))⟩
  have off (t : ℝ) (ht : t ∉ D) : f =ᶠ[𝓝 t] 0 := by
    filter_upwards [comp.isClosed.isOpen_compl.mem_nhds ht] with s hs
    simp only [f,(outside s hs).1,mul_zero,Pi.zero_apply]
  have ea := off a (fun ha => (lt_irrefl a) (inside ha))
  have ed := off d (fun hd => (lt_irrefl d) (window hd).2)
  have da : deriv f a = 0 := by simpa using ea.deriv_eq
  have db : deriv f d = 0 := by simpa using ed.deriv_eq
  let M := fun t => (1+h A t)*(p t)^2/16*(f t)^2
  let E := fun t => (deriv (deriv f) t)^2+2*((p t)^2+ν^2)*(deriv f t)^2+M t
  let F := fun t => Real.exp (H t)*b t
  have bounds : (∫ t in a..d, E t) ≤ ∫ t in a..d, (F t)^2 := by
    simp_rw [show ∀ t, (F t)^2 = (deriv (deriv f) t - 2*p t*deriv f t+(p t^2-ν^2-q t)*f t)^2 from
      fun t => congrArg (·^2) (act t).symm]
    have d1 := fun t => (sf.differentiable (by norm_num) t).hasDerivAt
    have d2 := fun t => (sf1.differentiable (by simp) t).hasDerivAt
    cases shift
    · exact T1CarlemanMode.convexified_mode_bound ab.le N ell amp d1 d2 sf2 ea.self_of_nhds ed.self_of_nhds da db
        (fun t ht => large t ht.1)
    · exact T1ShiftedMode.shifted_interval_energy ab.le N ell amp d1 d2 sf2 ea.self_of_nhds ed.self_of_nhds da db
        (fun t ht => large t ht.1)
  have pc : Continuous p := continuous_iff_continuousAt.mpr fun t => ((weights.2 t).2).continuousAt
  have hh : Continuous (h A) := continuous_const.mul (Real.continuous_exp.comp continuous_neg)
  have fc : Continuous f := sf.continuous
  have f1c := sf1.continuous
  have mc : Continuous M := by dsimp only [M]; fun_prop
  have ec : Continuous E := by dsimp only [E]; fun_prop
  have point (t : ℝ) : M t ≤ E t := by
    dsimp only [E]
    nlinarith only [sq_nonneg (deriv (deriv f) t),
      mul_nonneg (add_nonneg (sq_nonneg (p t)) (sq_nonneg ν)) (sq_nonneg (deriv f t))]
  have low := intervalIntegral.integral_mono_on (μ := volume) ab.le (mc.intervalIntegrable a d) (ec.intervalIntegrable a d)
    (fun t _ => point t)
  have sub (g : ℝ → ℝ) (van : ∀ t ∉ D, g t = 0) : support g ⊆ Ioc a d := by
    intro t ht
    have mem : t ∈ D := by by_contra no; exact ht (van t no)
    exact ⟨(window mem).1,(window mem).2.le⟩
  have msub := sub M (fun t ht => by simp [M,f,(outside t ht).1])
  have fsub := sub (fun t => (F t)^2) (fun t ht => by simp [F,(outside t ht).2])
  have result := low.trans bounds
  rwa [intervalIntegral.integral_eq_integral_of_support_subset msub,
    intervalIntegral.integral_eq_integral_of_support_subset fsub] at result


open QSR.LocalJet QSR.Target MvPolynomial Matrix

/-- Every physical projected field obeys the inequality on the whole real line,
with no choice of endpoints or of boundary data for the angular polynomial. -/
theorem physical_projection_mode (shift : Bool) {N ell : ℕ} (num : 3 ≤ N)
    {A R : ℝ} (amp : 0 ≤ A) (rp : 0 < R) (cap : A*R ≤ (N:ℝ)/2)
    {P : MvPolynomial (Fin 3) ℝ} (hom : P.IsHomogeneous ell)
    (harm : (∑ i : Fin 3, pderiv i (pderiv i P)) = 0)
    {u : Scalar} (cu : HasCompactSupport u) (su : ContDiff ℝ ∞ u)
    (support : ∀ x ∈ tsupport u, 0 < cartLength x ∧ cartLength x < R) :
    (∫ t, ((1+h A t)*(slope shift N A t)^2/16)*(Real.exp (K shift N A t)*modeC P u t)^2) ≤
      ∫ t, (Real.exp (K shift N A t)*modeB P u t)^2 := by
  have pos (x : V) (hx : x ∈ tsupport u) : 0 < x ⬝ᵥ x := Real.sqrt_pos.mp (support x hx).1
  obtain ⟨sc,_,ode⟩ := T1Projection.strong_log_mode hom harm cu su pos
  obtain ⟨comp,ins,out⟩ := test_radial_window cu support
  exact full_line_mode shift N ell amp comp ins (fun t ht => out P t ht) sc ode
    (fun _ ht => window_slope shift num amp rp cap ht)

#print axioms physical_projection_mode
#print axioms weight_derivatives
#print axioms window_slope
#print axioms full_line_mode
end T1PhysicalMode
