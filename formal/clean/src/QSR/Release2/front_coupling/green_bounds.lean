import QSR.Release2.circle_front_linear.circle_inverse

/-! Whole-circle, unnormalized squared L² estimates and differentiation of a true angular kernel. -/
noncomputable section
namespace QSR.FrontGreen
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
open QSR.CircleInverse
set_option maxHeartbeats 1000000
open private smooth_integral integral_parameter from QSR.Release2.circle_front_linear.circle_inverse

abbrev Cyl := ℝ × ℝ → ℝ

def dr (g : Cyl) (p : ℝ × ℝ) := deriv (fun r => g (r,p.2)) p.1

def energy (T : ℝ) (g : Cyl) (r : ℝ) := ∫ θ in (0:ℝ)..T, g (r,θ)^2

def conv (T : ℝ) (k g : Cyl) (p : ℝ × ℝ) :=
  ∫ s in (0:ℝ)..T, k (p.1,s)*g (p.1,p.2+s)

def center (T : ℝ) (g : Cyl) (p : ℝ × ℝ) :=
  g p-(∫ s in (0:ℝ)..T, g (p.1,s))/T

def regular (T : ℝ) (g : Cyl) : Prop := ContDiff ℝ ∞ g ∧ ∀ r, Periodic (fun θ => g (r,θ)) T

theorem dr_has {g : Cyl} (h : ContDiff ℝ ∞ g) (r θ : ℝ) :
    HasDerivAt (fun s => g (s,θ)) (dr g (r,θ)) r :=
  ((h.differentiable (by simp) (r,θ)).comp r ((hasFDerivAt_prodMk_left r θ).differentiableAt)).hasDerivAt

theorem dr_smooth {g : Cyl} (h : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (dr g) := by
  have df : dr g=fun p => fderiv ℝ g p (1,0) := by
    funext p
    exact ((dr_has h _ _).unique ((h.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))))
  rw [df]
  exact (h.contDiff_fderiv_apply (m:=∞) (by simp)).comp (contDiff_id.prodMk contDiff_const)

theorem regular.dr {T : ℝ} {g : Cyl} (h : regular T g) : regular T (dr g) := by
  refine ⟨dr_smooth h.1,fun r θ => ?_⟩
  have eqn : (fun s => g (s,θ+T))=(fun s => g (s,θ)) := funext fun s => h.2 s θ
  exact congrArg (fun f : ℝ → ℝ => deriv f r) eqn

theorem dr_add {g h : Cyl} (sg : ContDiff ℝ ∞ g) (sh : ContDiff ℝ ∞ h) : dr (g+h)=dr g+dr h := by
  funext p
  exact ((dr_has sg p.1 p.2).add (dr_has sh p.1 p.2)).deriv

theorem dr_sub {g h : Cyl} (sg : ContDiff ℝ ∞ g) (sh : ContDiff ℝ ∞ h) : dr (g-h)=dr g-dr h := by
  funext p
  exact ((dr_has sg p.1 p.2).sub (dr_has sh p.1 p.2)).deriv

theorem dr_mul {g h : Cyl} (sg : ContDiff ℝ ∞ g) (sh : ContDiff ℝ ∞ h) : dr (g*h)=dr g*h+g*dr h := by
  funext p
  exact ((dr_has sg p.1 p.2).mul (dr_has sh p.1 p.2)).deriv

theorem conv_smooth {T : ℝ} {k g : Cyl} (sk : ContDiff ℝ ∞ k) (sg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (conv T k g) :=
  smooth_integral ((sk.comp (f:=fun p : (ℝ×ℝ)×ℝ => (p.1.1,p.2)) (by fun_prop)).mul
    (sg.comp (f:=fun p : (ℝ×ℝ)×ℝ => (p.1.1,p.1.2+p.2)) (by fun_prop))) T

theorem conv_regular {T : ℝ} {k g : Cyl} (sk : ContDiff ℝ ∞ k) (h : regular T g) : regular T (conv T k g) := by
  refine ⟨conv_smooth sk h.1,fun r θ => ?_⟩
  unfold conv
  simp only [add_right_comm θ T,show ∀ t, g (r,t+T)=g (r,t) from h.2 r]

theorem dr_conv {T : ℝ} {k g : Cyl} (sk : ContDiff ℝ ∞ k) (sg : ContDiff ℝ ∞ g) :
    dr (conv T k g)=conv T (dr k) g+conv T k (dr g) := by
  funext p
  let form := fun q : ℝ × ℝ => k q * g (q.1,p.2+q.2)
  have sf : ContDiff ℝ ∞ form := sk.mul (sg.comp (f:=fun q : ℝ×ℝ => (q.1,p.2+q.2)) (by fun_prop))
  have pd (r t : ℝ) := (dr_has sk r t).mul (dr_has sg r (p.2+t))
  have hd := integral_parameter (f:=form) sf (d:=fun q => dr k q*g (q.1,p.2+q.2)+k q*dr g (q.1,p.2+q.2)) pd p.1 T
  rw [intervalIntegral.integral_add] at hd
  · exact hd.deriv
  · exact (((dr_smooth sk).continuous.comp (continuous_const.prodMk continuous_id)).mul
      (sg.continuous.comp (continuous_const.prodMk (continuous_const.add continuous_id)))).intervalIntegrable ..
  · exact ((sk.continuous.comp (continuous_const.prodMk continuous_id)).mul
      ((dr_smooth sg).continuous.comp (continuous_const.prodMk (continuous_const.add continuous_id)))).intervalIntegrable ..

theorem center_eq {T : ℝ} {g : Cyl} (h : regular T g) : center T g=g-conv T (fun _ => 1/T) g := by
  funext p
  change g p-_=g p-conv T (fun _ => 1/T) g p
  congr 1
  unfold conv
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_left (f:=fun s => g (p.1,s)),add_zero,
    (h.2 p.1).intervalIntegral_add_eq p.2 0,zero_add]
  ring

theorem center_regular {T : ℝ} {g : Cyl} (h : regular T g) : regular T (center T g) := by
  rw [center_eq h]
  have c := conv_regular (k:=fun _ => 1/T) contDiff_const h
  exact ⟨h.1.sub c.1,fun r => (h.2 r).sub (c.2 r)⟩

theorem dr_center {T : ℝ} {g : Cyl} (h : regular T g) : dr (center T g)=center T (dr g) := by
  rw [center_eq h,dr_sub h.1 (conv_smooth contDiff_const h.1),dr_conv contDiff_const h.1,center_eq h.dr]
  have z : conv T (dr (fun _ => 1/T)) g=0 := by funext p; simp [conv,dr]
  simp only [z,zero_add]

def kernel (T : ℝ) (a b : ℝ → ℝ) (p : ℝ×ℝ) : ℝ :=
  QSR.CircleInverse.weight (b p.1) p.2/(a p.1*QSR.CircleInverse.weight (b p.1) T)

theorem kernel_smooth {T : ℝ} (ht : 0<T) {a b : ℝ → ℝ} (sa : ContDiff ℝ ∞ a)
    (sb : ContDiff ℝ ∞ b) (nz : ∀ r, a r≠0) : ContDiff ℝ ∞ (kernel T a b) :=
  (QSR.CircleInverse.weight_smooth.comp (f:=fun p : ℝ×ℝ => (b p.1,p.2)) ((sb.comp contDiff_fst).prodMk contDiff_snd)).div
    ((sa.comp contDiff_fst).mul (QSR.CircleInverse.weight_smooth.comp (f:=fun p : ℝ×ℝ => (b p.1,T))
      ((sb.comp contDiff_fst).prodMk (contDiff_const (c:=T)))))
    (fun p => mul_ne_zero (nz p.1) (QSR.CircleInverse.weight_positive _ ht).ne')

theorem conv_kernel_is_recover (T : ℝ) (a b : ℝ → ℝ) (g : Cyl) (p : ℝ × ℝ) :
    conv T (kernel T a b) g p=QSR.CircleInverse.recover T (a p.1) (b p.1) (fun s => g (p.1,s)) p.2 := by
  unfold conv kernel QSR.CircleInverse.recover
  simp_rw [div_mul_eq_mul_div,div_eq_mul_inv]
  exact intervalIntegral.integral_mul_const _ _

private theorem circle_cauchy {T : ℝ} (hp : 0<T) {f : ℝ → ℝ} (hc : Continuous f) :
    (∫ t in (0:ℝ)..T, f t)^2 ≤ T*∫ t in (0:ℝ)..T, (f t)^2 := by
  let m := (∫ t in (0:ℝ)..T, f t)/T
  have one : 0 ≤ ∫ t in (0:ℝ)..T, (f t)^2-(2*m)*f t+m^2 :=
    intervalIntegral.integral_nonneg hp.le (fun t _ => by nlinarith [sq_nonneg (f t-m)])
  rw [intervalIntegral.integral_add (((hc.pow 2).sub (continuous_const.mul hc)).intervalIntegrable ..)
    (continuous_const.intervalIntegrable ..),intervalIntegral.integral_sub ((hc.pow 2).intervalIntegrable ..)
    ((continuous_const.mul hc).intervalIntegrable ..),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at one
  have eqn : m*T=(∫ t in (0:ℝ)..T, f t) := div_mul_cancel₀ _ hp.ne'
  rw [←eqn] at one ⊢
  nlinarith only [mul_nonneg hp.le one]

private theorem slice {g : Cyl} (hg : Continuous g) (r : ℝ) : Continuous (fun θ => g (r,θ)) :=
  hg.comp (continuous_const.prodMk continuous_id)

theorem conv_energy_uniform {T L R : ℝ} (ht : 0<T) {k : Cyl} (sk : Continuous k) :
    ∃ M ≥ 0, ∀ g : Cyl, regular T g → ∀ r ∈ Icc L R, energy T (conv T k g) r ≤ M*energy T g r := by
  obtain ⟨C,bound⟩ := (isCompact_Icc (a:=L) (b:=R)).prod (isCompact_Icc (a:=0) (b:=T))
    |>.exists_bound_of_continuousOn sk.continuousOn
  refine ⟨T^2*C^2,by positivity,fun g sg r hr => ?_⟩
  have cw : Continuous (conv T k g) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' _ 0 T
    exact (sk.comp (f:=fun q : (ℝ×ℝ)×ℝ => (q.1.1,q.2)) (by fun_prop)).mul
      (sg.1.continuous.comp (f:=fun q : (ℝ×ℝ)×ℝ => (q.1.1,q.1.2+q.2)) (by fun_prop))
  have each (θ : ℝ) : conv T k g (r,θ)^2≤T*(C^2*energy T g r) := by
    have st := (slice sg.1.continuous r).comp ((continuous_const (y:=θ)).add continuous_id)
    have sq : (∫ t in (0:ℝ)..T, (k (r,t)*g (r,θ+t))^2)≤∫ t in (0:ℝ)..T, C^2*g (r,θ+t)^2 := by
      apply intervalIntegral.integral_mono_on (μ:=volume) ht.le (((slice sk r).mul st).pow 2 |>.intervalIntegrable ..)
        ((continuous_const.mul (st.pow 2)).intervalIntegrable ..)
      intro t ht'
      have b : |k (r,t)|≤C := bound (r,t) ⟨hr,ht'⟩
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (b.trans (le_abs_self C))) (sq_nonneg _)
    have period : Periodic (fun u => g (r,u)^2) T := fun u => congrArg (fun z : ℝ => z^2) (sg.2 r u)
    have shift : (∫ t in (0:ℝ)..T, g (r,θ+t)^2)=energy T g r := by
      change (∫ t in (0:ℝ)..T, ((fun u => g (r,u)^2) (θ+t)))=_
      rw [intervalIntegral.integral_comp_add_left (f:=fun u => g (r,u)^2),add_zero,period.intervalIntegral_add_eq θ 0,zero_add]
      rfl
    rw [intervalIntegral.integral_const_mul,shift] at sq
    exact (circle_cauchy ht ((slice sk r).mul st)).trans (mul_le_mul_of_nonneg_left sq ht.le)
  have h := intervalIntegral.integral_mono_on (μ:=volume) ht.le (((slice cw r).pow 2).intervalIntegrable ..)
    (continuous_const.intervalIntegrable ..) (fun θ _ => each θ)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
  change (∫ θ in (0:ℝ)..T, conv T k g (r,θ)^2)≤_
  convert h using 1; ring

/-- One uniform bound for each circle in the stated radial band. -/
def Dom (T L R : ℝ) (Q : ℝ→ℝ) (g : Cyl) : Prop := ∃ M ≥ 0, ∀ r∈Icc L R, energy T g r≤M*Q r

theorem Dom.change {T L R : ℝ} {Q S : ℝ→ℝ} {g : Cyl} (h : Dom T L R Q g) (up : ∀ r, Q r≤S r) :
    Dom T L R S g := by
  obtain ⟨M,hm,b⟩ := h
  exact ⟨M,hm,fun r hr => (b r hr).trans (mul_le_mul_of_nonneg_left (up r) hm)⟩

theorem Dom.conv {T L R : ℝ} (ht : 0<T) {Q : ℝ→ℝ} {g k : Cyl} (sk : Continuous k) (sg : regular T g)
    (h : Dom T L R Q g) : Dom T L R Q (conv T k g) := by
  obtain ⟨M,m,allInputs⟩ := conv_energy_uniform (L:=L) (R:=R) ht sk
  have b := allInputs g sg
  obtain ⟨N,n,c⟩ := h
  refine ⟨M*N,mul_nonneg m n,fun r hr => ?_⟩
  rw [mul_assoc]
  exact (b r hr).trans (mul_le_mul_of_nonneg_left (c r hr) m)

theorem mul_energy_uniform {T L R : ℝ} (ht : 0<T) {k : Cyl} (sk : Continuous k) :
    ∃ M ≥ 0, ∀ g : Cyl, Continuous g → ∀ r ∈ Icc L R, energy T (k*g) r≤M*energy T g r := by
  obtain ⟨C,bd⟩ := ((isCompact_Icc (a:=L) (b:=R)).prod (isCompact_Icc (a:=0) (b:=T))).exists_bound_of_continuousOn sk.continuousOn
  refine ⟨C^2,sq_nonneg C,fun g sg r hr => ?_⟩
  have bound (t : ℝ) (ht' : t∈Icc 0 T) : (k (r,t)*g (r,t))^2≤C^2*g (r,t)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((bd (r,t) ⟨hr,ht'⟩).trans (le_abs_self C))) (sq_nonneg _)
  have each := intervalIntegral.integral_mono_on (μ:=volume) ht.le ((((slice sk r).mul (slice sg r)).pow 2).intervalIntegrable ..)
    ((continuous_const.mul ((slice sg r).pow 2)).intervalIntegrable ..) bound
  rw [intervalIntegral.integral_const_mul] at each
  exact each

theorem Dom.mul {T L R : ℝ} (ht : 0<T) {Q : ℝ→ℝ} {g k : Cyl} (sk : Continuous k) (sg : Continuous g)
    (h : Dom T L R Q g) : Dom T L R Q (k*g) := by
  obtain ⟨C,c,allInputs⟩ := mul_energy_uniform (L:=L) (R:=R) ht sk
  obtain ⟨M,m,b⟩ := h
  refine ⟨C*M,mul_nonneg c m,fun r hr => ?_⟩
  rw [mul_assoc]
  exact (allInputs g sg r hr).trans (mul_le_mul_of_nonneg_left (b r hr) c)

theorem energy_combine {T : ℝ} (ht : 0<T) {g k u : Cyl}
    (sg : Continuous g) (sk : Continuous k) (su : Continuous u)
    (point : ∀ p, u p^2≤2*g p^2+2*k p^2)
    (r : ℝ) : energy T u r≤2*energy T g r+2*energy T k r := by
  have s1 := (continuous_const (y:=(2:ℝ))).mul ((slice sg r).pow 2)
  have s2 := (continuous_const (y:=(2:ℝ))).mul ((slice sk r).pow 2)
  have est := intervalIntegral.integral_mono_on (μ:=volume) ht.le (((slice su r).pow 2).intervalIntegrable ..)
    ((s1.add s2).intervalIntegrable ..) (fun t _ => point (r,t))
  rw [intervalIntegral.integral_add (s1.intervalIntegrable ..) (s2.intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at est
  change energy T u r≤2*energy T g r+2*energy T k r at est
  exact est

theorem Dom.combine {T L R : ℝ} (ht : 0<T) {Q : ℝ→ℝ} {g k u : Cyl}
    (sg : Continuous g) (sk : Continuous k) (su : Continuous u)
    (point : ∀ p, u p^2≤2*g p^2+2*k p^2)
    (hg : Dom T L R Q g) (hk : Dom T L R Q k) : Dom T L R Q u := by
  obtain ⟨M,m,b⟩ := hg
  obtain ⟨N,n,c⟩ := hk
  refine ⟨2*M+2*N,by positivity,fun r hr => ?_⟩
  nlinarith only [energy_combine ht sg sk su point r,b r hr,c r hr]

theorem Dom.add {T L R : ℝ} (ht : 0<T) {Q : ℝ→ℝ} {g k : Cyl} (sg : Continuous g) (sk : Continuous k)
    (a : Dom T L R Q g) (b : Dom T L R Q k) : Dom T L R Q (g+k) :=
  Dom.combine ht sg sk (sg.add sk) (fun p => by change (g p+k p)^2≤_; nlinarith [sq_nonneg (g p-k p)]) a b

theorem Dom.sub {T L R : ℝ} (ht : 0<T) {Q : ℝ→ℝ} {g k : Cyl} (sg : Continuous g) (sk : Continuous k)
    (a : Dom T L R Q g) (b : Dom T L R Q k) : Dom T L R Q (g-k) :=
  Dom.combine ht sg sk (sg.sub sk) (fun p => by change (g p-k p)^2≤_; nlinarith [sq_nonneg (g p+k p)]) a b

theorem Dom.center {T L R : ℝ} (ht : 0<T) {Q : ℝ→ℝ} {g : Cyl} (sg : regular T g)
    (b : Dom T L R Q g) : Dom T L R Q (center T g) := by
  rw [center_eq sg]
  exact Dom.sub ht sg.1.continuous (conv_smooth contDiff_const sg.1).continuous b (Dom.conv ht continuous_const sg b)

#print axioms conv_energy_uniform
#print axioms mul_energy_uniform
#print axioms dr_conv
#print axioms dr_center
#print axioms conv_kernel_is_recover
end QSR.FrontGreen
