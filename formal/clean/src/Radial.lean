import SliceControl
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The other branch of the slice argument. The angular flux is killed
by translation before comparing any radial weights. -/
noncomputable section
namespace QSR.Slice
open MeasureTheory Set Filter
open scoped Topology

abbrev Cylinder := ℝ → Torus → ℝ

theorem angular_cancel {q k dk : Torus → ℝ} {v : Dir}
    (hq : Continuous q) (hk : Continuous k) (hd : Continuous dk)
    (inv : ∀ y t, q (y+shift v t) = q y)
    (diff : ∀ y t, HasDerivAt (fun x => k (y+shift v x)) (dk (y+shift v t)) t) :
    (∫ y, q y * (k y * dk y) ∂haar) = 0 := by
  let f := fun y => k y * k y / 2
  have df (y : Torus) (t : ℝ) : HasDerivAt (fun x => f (y+shift v x))
      (k (y+shift v t)*dk (y+shift v t)) t := by
    convert ((diff y t).mul (diff y t)).div_const 2 using 1
    ring
  have e := corr_deriv haar hq ((hk.mul hk).div_const 2) (hk.mul hd) df 0
  have c : (fun t => corr haar q f (shift v t)) = (fun _ => corr haar q f 0) := by
    funext t
    unfold corr
    rw [← integral_add_right_eq_self (fun y => q y * f (y+0)) (shift v t)]
    simp only [add_zero,inv]
  change HasDerivAt (fun t => corr haar q f (shift v t)) _ _ at e
  rw [c] at e
  have z := e.unique (hasDerivAt_const (0:ℝ) (corr haar q f 0))
  simpa [corr,shift,AddCircle.coe_zero] using z

/-- N is the cut-off Dk, F includes the radial cutoff error.
The coefficient A already includes the cutoff. No division by D or k. -/
structure Transport (N Nr F : Torus → ℝ) (C : ℝ) where
  v : Dir
  k : Torus → ℝ
  dk : Torus → ℝ
  A : Torus → ℝ
  q : Torus → ℝ
  c : Torus → ℝ
  hk : Continuous k
  hd : Continuous dk
  hq : Continuous q
  inv : ∀ y t, q (y+shift v t) = q y
  diff : ∀ y t, HasDerivAt (fun x => k (y+shift v x)) (dk (y+shift v t)) t
  mult : ∀ y, N y * A y = q y * k y
  eqn : ∀ y, Nr y = c y * N y + F y + A y * dk y
  coeff : ∀ y, c y ≤ C

variable {C h : ℝ} {N Nr F : Torus → ℝ}

theorem Transport.slope (e : Transport N Nr F C)
    (hn : Continuous N) (hr : Continuous Nr) (hf : Continuous F)
    (hp : 0 ≤ h) (big : 4*C ≤ h) :
    8*h*(∫ y, N y * Nr y ∂haar) ≤ 3*h^2*sq haar N + 16*sq haar F := by
  have kill := angular_cancel e.hq e.hk e.hd e.inv e.diff
  have pt (y : Torus) : 8*h*(N y*Nr y) ≤ 3*h^2*N y^2 + 16*F y^2 +
      8*h*(e.q y * (e.k y * e.dk y)) := by
    rw [e.eqn]
    have a := congrArg (fun x : ℝ => h*x*e.dk y) (e.mult y)
    dsimp at a
    have b : 4*e.c y ≤ h := by linarith [e.coeff y]
    linarith only [a,mul_le_mul_of_nonneg_right b
      (mul_nonneg hp (sq_nonneg (N y))),sq_nonneg (h*N y - 4*F y)]
  have g₁ := intC (μ:=haar) ((continuous_const (y:=3*h^2)).mul (hn.pow 2))
  have g₂ := intC (μ:=haar) ((continuous_const (y:=(16:ℝ))).mul (hf.pow 2))
  have g₃ := intC (μ:=haar) ((continuous_const (y:=8*h)).mul (e.hq.mul (e.hk.mul e.hd)))
  have z := integral_mono (intC ((continuous_const (y:=8*h)).mul (hn.mul hr)))
    ((g₁.add g₂).add g₃) pt
  simp only [Pi.add_apply] at z
  rw [integral_add (show Integrable (fun y => 3*h^2*N y^2 + 16*F y^2) haar from g₁.add g₂) g₃,
    integral_add g₁ g₂,integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,
    kill,mul_zero,add_zero] at z
  exact z

theorem cont_mean {f : Cylinder} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun r => ∫ y, f r y ∂haar) := by
  simpa using continuous_parametric_integral_of_continuous (μ:=haar) hf isCompact_univ

theorem cont_slice {f : Cylinder} (hf : Continuous (Function.uncurry f)) (r : ℝ) :
    Continuous (f r) := hf.comp (continuous_const.prodMk continuous_id)

theorem cont_sq {f : Cylinder} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun r => sq haar (f r)) :=
  cont_mean (f:=fun r y => (f r y)^2) (hf.pow 2)

theorem deriv_sq {f g : Cylinder}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (dif : ∀ r y, HasDerivAt (fun t => f t y) (g r y) r) (r : ℝ) :
    HasDerivAt (fun t => sq haar (f t)) (2*(∫ y, f r y * g r y ∂haar)) r := by
  have hc : Continuous (fun z : ℝ × Torus => 2*(f z.1 z.2*g z.1 z.2)) :=
    continuous_const.mul (hf.mul hg)
  obtain ⟨c,h⟩ := ((isCompact_closedBall r 1).prod (isCompact_univ (X:=Torus))).exists_bound_of_continuousOn
    hc.continuousOn
  rw [← integral_const_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=haar)
    (F:=fun t y => (f t y)^2) (F':=fun t y => 2*(f t y*g t y))
    (bound:=fun _ => c) zero_lt_one
    (Eventually.of_forall fun t => ((cont_slice hf t).pow 2).aestronglyMeasurable)
    (intC ((cont_slice hf r).pow 2))
    (continuous_const.mul ((cont_slice hf r).mul (cont_slice hg r))).aestronglyMeasurable
    (Eventually.of_forall fun y t ht => h (t,y) ⟨Metric.ball_subset_closedBall ht,mem_univ _⟩)
    (integrable_const _) (Eventually.of_forall fun y t _ => ?_)).2
  simp only [pow_two]
  convert (dif t y).mul (dif t y) using 1
  ring

/-- Real radial coordinate. The endpoints are outside the support of N.
The integration below uses dr, with no radial Jacobian inside the angular cancellation. -/
structure Band (m C : ℝ) where
  a : ℝ
  b : ℝ
  ab : a ≤ b
  φ : ℝ → ℝ
  dφ : ℝ → ℝ
  hφ : ∀ r, HasDerivAt φ (dφ r) r
  hdφ : Continuous dφ
  neg : ∀ r ∈ Icc a b, dφ r ≤ -m
  N : Cylinder
  Nr : Cylinder
  F : Cylinder
  hn : Continuous (Function.uncurry N)
  hr : Continuous (Function.uncurry Nr)
  hf : Continuous (Function.uncurry F)
  dn : ∀ r y, HasDerivAt (fun x => N x y) (Nr r y) r
  left : ∀ y, N a y = 0
  right : ∀ y, N b y = 0
  transport : ∀ r ∈ Icc a b, Nonempty (Transport (N r) (Nr r) (F r) C)

variable {m : ℝ} (l : Band m C)

def Band.w (t r : ℝ) := Real.exp (t*l.φ r)
def Band.den (f : Cylinder) (t r : ℝ) := l.w t r * sq haar (f r)
def Band.int (f : Cylinder) (t : ℝ) := ∫ r in l.a..l.b, l.den f t r
def Band.rate (t r : ℝ) := l.w t r *
  (t*l.dφ r*sq haar (l.N r) + 2*(∫ y, l.N r y*l.Nr r y ∂haar))

theorem Band.cont_w (t : ℝ) : Continuous (l.w t) :=
  (continuous_const.mul (continuous_iff_continuousAt.mpr fun r => (l.hφ r).continuousAt)).rexp

theorem Band.cont_den {f : Cylinder} (hf : Continuous (Function.uncurry f)) (t : ℝ) :
    Continuous (l.den f t) := (l.cont_w t).mul (cont_sq hf)

theorem Band.cont_rate (t : ℝ) : Continuous (l.rate t) :=
  (l.cont_w t).mul ((((continuous_const.mul l.hdφ).mul (cont_sq l.hn))).add
    (continuous_const.mul (cont_mean (f:=fun r y => l.N r y*l.Nr r y) (l.hn.mul l.hr))))

theorem Band.deriv_den (t r : ℝ) : HasDerivAt (l.den l.N t) (l.rate t r) r := by
  have hp := ((l.hφ r).const_mul t).exp
  convert hp.mul (deriv_sq l.hn l.hr l.dn r) using 1
  unfold rate w
  ring

theorem Band.zero (t : ℝ) : (∫ r in l.a..l.b, l.rate t r) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => l.deriv_den t r)
    ((l.cont_rate t).intervalIntegrable _ _)]
  simp [den,sq,l.left,l.right]

theorem Band.pointwise {t : ℝ} (hm : 0 < m) (ht : 0 ≤ t) (big : 4*C ≤ m*t)
    (r : ℝ) (mem : r ∈ Icc l.a l.b) :
    (m*t)^2 * l.den l.N t r + 4*(m*t) * l.rate t r ≤ 16 * l.den l.F t r := by
  obtain ⟨e⟩ := l.transport r mem
  have sl := e.slope (cont_slice l.hn r) (cont_slice l.hr r) (cont_slice l.hf r)
    (mul_nonneg hm.le ht) big
  have q := mul_le_mul_of_nonneg_right (l.neg r mem)
    (show 0 ≤ 4*m*t^2*sq haar (l.N r) from mul_nonneg (by positivity) (sq_pos _ _))
  have w0 : 0 ≤ l.w t r := (Real.exp_pos _).le
  unfold den rate
  linarith only [mul_le_mul_of_nonneg_left sl w0,mul_le_mul_of_nonneg_left q w0]

theorem Band.estimate {t : ℝ} (hm : 0 < m) (ht : 0 ≤ t) (big : 4*C ≤ m*t) :
    (m*t)^2 * l.int l.N t ≤ 16 * l.int l.F t := by
  have i₁ := ((continuous_const (y:=(m*t)^2)).mul (l.cont_den l.hn t)).intervalIntegrable
    (μ:=volume) l.a l.b
  have i₂ := ((continuous_const (y:=4*(m*t))).mul (l.cont_rate t)).intervalIntegrable
    (μ:=volume) l.a l.b
  have i₃ := ((continuous_const (y:=(16:ℝ))).mul (l.cont_den l.hf t)).intervalIntegrable
    (μ:=volume) l.a l.b
  have z := intervalIntegral.integral_mono_on l.ab (i₁.add i₂) i₃ (l.pointwise hm ht big)
  simp only [Pi.add_apply] at z
  rw [intervalIntegral.integral_add i₁ i₂,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,l.zero,
    mul_zero,add_zero] at z
  exact z

end QSR.Slice
