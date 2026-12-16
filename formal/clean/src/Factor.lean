import DiskFinish

/-! A smooth quadratic factorization on a transverse disk.
Use the weighted second derivative on radial segments. -/
noncomputable section
namespace QSR.Integration.Plate
open QSR.Target QSR.Projection.Gauged.Taylor
open Set Filter MeasureTheory
open scoped Topology ContDiff

abbrev HForm := Plane →L[ℝ] Plane →L[ℝ] ℝ

def radialHessian (f : Plane → ℝ) (w : Plane × ℝ) : HForm :=
  (2*(1-w.2)) • fderiv ℝ (fderiv ℝ f) (w.2 • w.1)

def meanHessian (f : Plane → ℝ) (z : Plane) : HForm :=
  ∫ t in (0:ℝ)..1, radialHessian f (z,t)

theorem meanHessian_zero (f : Plane → ℝ) :
    meanHessian f 0 = fderiv ℝ (fderiv ℝ f) 0 := by
  have scalar : (∫ t in (0:ℝ)..1, 2*(1-t)) = 1 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        (continuous_id'.intervalIntegrable _ _),intervalIntegral.integral_const,integral_id]
    norm_num
  unfold meanHessian radialHessian
  simp only [smul_zero]
  rw [intervalIntegral.integral_smul_const (fun t : ℝ => 2*(1-t))
    (fderiv ℝ (fderiv ℝ f) 0),scalar,one_smul]

variable {f : Plane → ℝ}

theorem radialHessian_smooth {z : Plane} {t : ℝ} (s : ContDiffAt ℝ ∞ f (t • z)) :
    ContDiffAt ℝ ∞ (radialHessian f) (z,t) := by
  have h : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ f)) (t • z) :=
    (s.fderiv_right (m:=∞) (by simp)).fderiv_right (by simp)
  have a : ContDiffAt ℝ ∞ (fun w : Plane × ℝ => 2*(1-w.2)) (z,t) := by fun_prop
  have b : ContDiffAt ℝ ∞ (fun w : Plane × ℝ => w.2 • w.1) (z,t) := by fun_prop
  exact a.smul (h.comp (z,t) b)

theorem meanHessian_smooth (s : smooth f) :
    ∀ᶠ z in 𝓝 (0:Plane), ContDiffAt ℝ ∞ (meanHessian f) z ∧
      ∀ t ∈ uIcc (0:ℝ) 1, ContDiffAt ℝ ∞ f (t • z) := by
  obtain ⟨r,pos,inside⟩ := Metric.eventually_nhds_iff.mp s
  have all (z : Plane) (hz : z ∈ Metric.ball (0:Plane) r) (t : ℝ)
      (ht : t ∈ uIcc (0:ℝ) 1) : ContDiffAt ℝ ∞ f (t • z) := by
    rw [uIcc_of_le zero_le_one] at ht
    exact inside ((convex_ball (0:Plane) r).smul_mem_of_zero_mem (Metric.mem_ball_self pos) hz ht)
  filter_upwards [Metric.ball_mem_nhds (0:Plane) pos] with z hz
  exact ⟨tokamak_fixed_interval_integral_smooth (F:=radialHessian f)
    Metric.isOpen_ball (fun y hy t ht => radialHessian_smooth (all y hy t ht)) hz,all z hz⟩

theorem radial_deriv {z : Plane} {t : ℝ} (s : ContDiffAt ℝ ∞ f (t • z)) :
    HasDerivAt (fun r : ℝ => 2 * (f (r • z) + (1-r) * fderiv ℝ f (r • z) z))
      (radialHessian f (z,t) z z) t := by
  have line : HasDerivAt (fun r : ℝ => r • z) z t := by
    simpa using (hasDerivAt_id' t).smul_const z
  have g := (s.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t line
  have h := ((s.fderiv_right (m:=∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t line
  have a := (ContinuousLinearMap.apply ℝ ℝ z).hasFDerivAt.comp_hasDerivAt t h
  have d := (g.add (((hasDerivAt_id' t).const_sub 1).mul a)).const_mul 2
  convert d using 1
  simp only [radialHessian,ContinuousLinearMap.smul_apply,smul_eq_mul,Function.comp_apply,
    ContinuousLinearMap.fderiv,ContinuousLinearMap.apply_apply]
  ring

theorem meanHessian_diagonal (hz : f 0 = 0) (df : fderiv ℝ f 0 = 0)
    {z : Plane} (s : ∀ t ∈ uIcc (0:ℝ) 1, ContDiffAt ℝ ∞ f (t • z)) :
    meanHessian f z z z = 2*f z := by
  let R := fun t : ℝ => radialHessian f (z,t)
  have con : ContinuousOn R (uIcc (0:ℝ) 1) := by
    intro t ht
    exact ((radialHessian_smooth (s t ht)).continuousAt.comp
      (f:=fun t : ℝ => (z,t)) (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  let L : HForm →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ z).comp
    (ContinuousLinearMap.apply ℝ (Plane →L[ℝ] ℝ) z)
  have diff (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :=
    radial_deriv (s t ht)
  change L (∫ t in (0:ℝ)..1, R t) = _
  have hL : (∫ t in (0:ℝ)..1, L (R t)) = L (∫ t in (0:ℝ)..1, R t) :=
    ContinuousLinearMap.intervalIntegral_comp_comm (𝕜:=ℝ) (E:=HForm) (F:=ℝ) (a:=0) (b:=1)
      (f:=R) (μ:=volume) L con.intervalIntegrable
  rw [← hL,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f':=fun t => L (R t)) diff (L.continuous.comp_continuousOn con).intervalIntegrable]
  simp [hz,df]

theorem form_diagonal (L : HForm) (z : Plane) :
    L z z = L (1,0) (1,0)*z.1^2 +
      2*((L (1,0) (0,1) + L (0,1) (1,0))/2)*z.1*z.2 + L (0,1) (0,1)*z.2^2 := by
  have w : z = z.1 • (1,0) + z.2 • (0,1) := by ext <;> simp
  calc
    L z z = L (z.1 • (1,0) + z.2 • (0,1)) (z.1 • (1,0) + z.2 • (0,1)) :=
      congrArg (fun v => L v v) w
    _ = _ := by
      simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
        smul_eq_mul]
      ring

theorem factor {f : Plane → ℝ} {a b : ℝ} (sm : smooth f) (hz : f 0 = 0)
    (df : fderiv ℝ f 0 = 0)
    (dd : ∀ z : Plane, fderiv ℝ (fderiv ℝ f) 0 z z = b*z.1^2 + a*z.2^2) :
    ∃ A B C : Plane → ℝ, smooth A ∧ smooth B ∧ smooth C ∧ A 0 = b ∧ B 0 = 0 ∧ C 0 = a ∧
      ∀ᶠ z : Plane in 𝓝 0, 2*f z = A z*z.1^2 + 2*B z*z.1*z.2 + C z*z.2^2 := by
  let L := meanHessian f
  let A := fun z => L z (1,0) (1,0)
  let B := fun z => (L z (1,0) (0,1) + L z (0,1) (1,0))/2
  let C := fun z => L z (0,1) (0,1)
  have smL := meanHessian_smooth sm
  have cs (u v : Plane) : smooth (fun z => L z u v) := by
    filter_upwards [smL] with z h
    exact (h.1.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have base (z : Plane) : L 0 z z = b*z.1^2 + a*z.2^2 := by
    unfold L
    rw [meanHessian_zero,dd]
  have za : A 0 = b := by simpa [A] using base (1,0)
  have zc : C 0 = a := by simpa [C] using base (0,1)
  have zb : B 0 = 0 := by
    have rel (z : Plane) : L 0 z z = A 0*z.1^2 + 2*B 0*z.1*z.2 + C 0*z.2^2 :=
      form_diagonal (L 0) z
    have h := rel (1,1)
    rw [za,zc,base] at h
    norm_num at h
    linarith
  refine ⟨A,B,C,cs _ _,?_,cs _ _,za,zb,zc,?_⟩
  · filter_upwards [cs (1,0) (0,1),cs (0,1) (1,0)] with z h k
    exact (h.add k).div_const 2
  · filter_upwards [smL] with z h
    rw [← meanHessian_diagonal hz df h.2]
    exact form_diagonal (L z) z

end QSR.Integration.Plate
