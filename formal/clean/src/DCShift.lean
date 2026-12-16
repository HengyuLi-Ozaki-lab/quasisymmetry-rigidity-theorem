import DCBase

/-! Steklov averaging on an actual coordinate segment. -/
noncomputable section
namespace QSR.DC
open QSR.FrontCarleman QSR.FrontCarleman.Smooth QSR.LocalJet
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
open private smooth_integral integral_parameter from QSR.Release2.circle_front_linear.circle_inverse
set_option maxHeartbeats 1300000

variable {K : Set V} {f g p : Smooth} {i j : Idx} {t h : ℝ}

def jump (i : Idx) (h s : ℝ) := (s*h) • basisVec i
def av (i : Idx) (h : ℝ) (f : Smooth) : Smooth :=
  ⟨fun x => ∫ s in (0:ℝ)..1, f (x + jump i h s),
   smooth_integral (f:=fun z : V × ℝ => f (z.1 + jump i h z.2))
     (f.regular.comp (by unfold jump; fun_prop)) 1⟩

theorem jump_norm (i : Idx) (hh : 0 ≤ h) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ‖jump i h s‖ ≤ h := by
  rw [jump,norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hs.1 hh)]
  simp only [basisVec,Pi.norm_single,norm_one,mul_one]
  exact mul_le_of_le_one_left hh hs.2

theorem Small.av (hf : Small K f) (i : Idx) (hh : 0 ≤ h) :
    Small (cthickening h K) (DC.av i h f) := by
  apply closure_minimal _ isClosed_cthickening
  intro x hx
  by_contra bad
  apply hx
  change (∫ s in (0:ℝ)..1, f (x+jump i h s))=0
  refine Eq.trans ?_ (intervalIntegral.integral_zero (a:=(0:ℝ)) (b:=1) (μ:=volume) (E:=ℝ))
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  by_contra nz
  exact bad (mem_cthickening_of_dist_le x _ h K (hf (subset_tsupport _ nz))
    (by rw [dist_self_add_right]; exact jump_norm i hh hs))

theorem av_D (i j : Idx) (h : ℝ) (f : Smooth) : D j (av i h f) = av i h (D j f) := by
  apply Smooth.mk.injEq .. |>.mpr
  funext x
  let a := fun z : ℝ × ℝ => f (x + z.1 • basisVec j + jump i h z.2)
  let b := fun z : ℝ × ℝ => D j f (x + z.1 • basisVec j + jump i h z.2)
  have da : ContDiff ℝ ∞ a := f.regular.comp (by unfold jump; fun_prop)
  have dv (r : ℝ) : HasDerivAt (fun y : ℝ => x+y • basisVec j) (basisVec j) r := by
    simpa using (((hasDerivAt_id' r).smul_const (basisVec j)).const_add x)
  have dd (r s : ℝ) : HasDerivAt (fun y => a (y,s)) (b (r,s)) r :=
    (f.regular.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
      ((dv r).add_const (jump i h s))
  have key := ((av i h f).regular.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    0 (dv 0)
  have eq := key.unique (integral_parameter da dd 0 1)
  simp only [b, zero_smul,add_zero] at eq
  exact eq

theorem av_sub (i : Idx) (h : ℝ) (f g : Smooth) : av i h (f-g) = av i h f - av i h g := by
  apply Smooth.mk.injEq .. |>.mpr
  funext x
  have ct (u : Smooth) : Continuous (fun s => u (x+jump i h s)) :=
    u.regular.continuous.comp (by unfold jump; fun_prop)
  exact intervalIntegral.integral_sub ((ct f).intervalIntegrable ..) ((ct g).intervalIntegrable ..)

theorem along (i : Idx) (h : ℝ) (f : Smooth) (x : V) (s : ℝ) :
    HasDerivAt (fun r => f (x+jump i h r)) (h*D i f (x+jump i h s)) s := by
  have dv : HasDerivAt (fun r => x+jump i h r) (h • basisVec i) s := by
    simpa only [jump,one_mul] using ((((hasDerivAt_id' s).mul_const h).smul_const (basisVec i)).const_add x)
  have d := (f.regular.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s dv
  rw [map_smul] at d
  exact d

theorem endpoint (i : Idx) (h : ℝ) (f : Smooth) (x : V) :
    h * D i (av i h f) x = f (x+jump i h 1) - f x := by
  rw [av_D]
  change h*(∫ s in (0:ℝ)..1,D i f (x+jump i h s)) = _
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => along i h f x s)
      ((continuous_const.mul ((D i f).regular.continuous.comp
        (show Continuous (fun s => x+jump i h s) by unfold jump; fun_prop))).intervalIntegrable ..)]
  simp [jump]

theorem difference (i : Idx) (h : ℝ) (f : Smooth) (x : V) :
    (av i h f - f) x = h*(∫ s in (0:ℝ)..1, (1-s)*D i f (x+jump i h s)) := by
  have dv (s : ℝ) : HasDerivAt (fun z : ℝ => (1-z)*f (x+jump i h z))
      (-f (x+jump i h s)+h*((1-s)*D i f (x+jump i h s))) s := by
    convert (((hasDerivAt_id' s).const_sub 1).mul (along i h f x s)) using 1
    ring
  have ct (u : Smooth) : Continuous (fun s => u (x+jump i h s)) :=
    u.regular.continuous.comp (by unfold jump; fun_prop)
  have a := (ct f).neg.intervalIntegrable (μ:=volume) 0 1
  have b := (continuous_const.mul ((continuous_const.sub continuous_id').mul
      (ct (D i f))) : Continuous (fun s => h*((1-s)*D i f (x+jump i h s)))).intervalIntegrable
        (μ:=volume) 0 1
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => dv s) (a.add b)
  rw [intervalIntegral.integral_add a b] at e
  simp only [Pi.add_apply,Pi.neg_apply,
    intervalIntegral.integral_neg,intervalIntegral.integral_const_mul,sub_self,zero_mul,
    sub_zero,one_mul,jump,zero_smul,add_zero] at e
  change (∫ s in (0:ℝ)..1, f (x+jump i h s))-f x = _
  unfold jump
  linarith only [e]

end QSR.DC
