import GlobalTF
import Mathlib.Analysis.Calculus.LocalExtr.Basic
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTJ
open FaceZ





open Time0s Time0t EndW0r CommonTB
open CommonTF (Clock eps Local)

variable {χ c p w a b f : ℝ} {i : ℂ}

open Set Filter Metric
open scoped Topology

def Ellipse (x : ℝ → ℝ) (χ p w a b f : ℝ) : Prop :=
  ∀ t, (χ*deriv x t+x t^2-2*p*x t-a)^2+w^2*x t^2+2*w*b*x t=f

theorem flat {x D N : ℝ → ℝ} {s : ℝ} (dx : Differentiable ℝ x)
    (cd : Continuous D) (cn : Continuous N) (nz : D s≠0)
    (eq : ∀ t, D t*deriv x t+N t*(x t-x s)=0) :
    ∀ᶠ t in 𝓝 s, x t=x s := by
  let r := (D s)^2/2
  have pos : 0<r := by unfold r; positivity
  have high : r<(D s)^2 := by unfold r; nlinarith [sq_pos_of_ne_zero nz]
  let C : ℝ → ℝ := fun t => N t*D t / max ((D t)^2) r
  have cc : Continuous C := (cn.mul cd).div ((cd.pow 2).max continuous_const)
    (fun t => (lt_of_lt_of_le pos (le_max_right _ _)).ne')
  let F := fun t => ∫ u in s..t, C u
  have dF (t : ℝ) : HasDerivAt F (C t) t :=
    intervalIntegral.integral_hasDerivAt_right (cc.intervalIntegrable _ _)
      cc.stronglyMeasurable.stronglyMeasurableAtFilter cc.continuousAt
  let Y := fun t => Real.exp (F t)*(x t-x s)
  have nh : ∀ᶠ t in 𝓝 s, r<(D t)^2 :=
    (cd.pow 2).continuousAt (isOpen_Ioi.mem_nhds high)
  obtain ⟨u,hu,sub⟩ := Metric.mem_nhds_iff.mp nh
  have dy (t : ℝ) (ht : t∈ball s u) : HasDerivAt Y 0 t := by
    have h : r<(D t)^2 := sub ht
    have d : D t ≠ 0 := by intro z;rw [z] at h; norm_num at h;linarith
    have e : C t*D t=N t := by
      unfold C
      rw [max_eq_left h.le,pow_two,←div_div,div_mul_cancel₀ _ d,mul_div_cancel_right₀ _ d]
    have p : C t*(x t-x s)+deriv x t=0 := by
      apply mul_left_cancel₀ d
      linear_combination (x t-x s)*e+eq t
    convert (dF t).exp.mul ((dx t).hasDerivAt.sub_const (x s)) using 1
    linear_combination -Real.exp (F t)*p
  obtain ⟨c,hc⟩ := isOpen_ball.exists_is_const_of_deriv_eq_zero
    (convex_ball s u).isPreconnected
    (show DifferentiableOn ℝ Y (ball s u) from
      fun t ht => (dy t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (dy t ht).deriv)
  filter_upwards [ball_mem_nhds s hu] with t ht
  have z : Y t=0 := by
    rw [hc t ht,←hc s (mem_ball_self hu)]
    simp only [Y,sub_self,mul_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (Real.exp_ne_zero _))

theorem critical {x : ℝ → ℝ} (ax : ∀ t, AnalyticAt ℝ x t)
    (free : ∀ s, ¬(∀ᶠ t in 𝓝 s, x t=x s))
    (e : Ellipse x χ p w a b f) (nz : χ≠0) {s : ℝ} (d : deriv x s=0) :
    x s^2-2*p*x s-a=0 ∧ w^2*x s^2+2*w*b*x s=f := by
  have ds := e s
  rw [d,mul_zero,zero_add] at ds
  suffices h : x s^2-2*p*x s-a=0 by
    refine ⟨h,?_⟩
    rw [h] at ds
    linarith
  by_contra n
  let P := fun t => x t^2-2*p*x t-a
  let D := fun t => χ*(χ*deriv x t+2*P t)
  let N := fun t => (x t+x s-2*p)*(P t+P s)+w^2*(x t+x s)+2*w*b
  have dx : Differentiable ℝ x := fun t => (ax t).differentiableAt
  have cx := dx.continuous
  have cdx : Continuous (deriv x) := continuous_iff_continuousAt.mpr
    fun t => (ax t).deriv.continuousAt
  have cp : Continuous P := ((cx.pow 2).sub (continuous_const.mul cx)).sub continuous_const
  have cd : Continuous D :=
    continuous_const.mul ((continuous_const.mul cdx).add (continuous_const.mul cp))
  have cn : Continuous N := by
    unfold N
    fun_prop
  have dn : D s≠0 := by
    unfold D
    rw [d,mul_zero,zero_add]
    exact mul_ne_zero nz (mul_ne_zero two_ne_zero n)
  apply free s
  apply flat dx cd cn dn
  intro t
  unfold D N P
  linear_combination e t-ds

theorem ends {x : ℝ → ℝ} (ax : ∀ t, AnalyticAt ℝ x t)
    (free : ∀ s, ¬(∀ᶠ t in 𝓝 s, x t=x s))
    (per : ∃ t, t≠0 ∧ Function.Periodic x t)
    (e : Ellipse x χ p w a b f) (nz : χ≠0) :
    ∃ s t : ℝ, s≠t ∧ (s^2-2*p*s-a=0 ∧ w^2*s^2+2*w*b*s=f) ∧
      (t^2-2*p*t-a=0 ∧ w^2*t^2+2*w*b*t=f) := by
  obtain ⟨u,nu,pu⟩ := per
  have cx : Continuous x := continuous_iff_continuousAt.mpr fun t => (ax t).continuousAt
  have c := pu.compact_of_continuous nu cx
  obtain ⟨_,⟨s,rfl⟩,lo⟩ := c.exists_isMinOn (range_nonempty _) continuousOn_id
  obtain ⟨_,⟨t,rfl⟩,hi⟩ := c.exists_isMaxOn (range_nonempty _) continuousOn_id
  have l (u : ℝ) : x s≤x u := lo (mem_range_self _)
  have a (u : ℝ) : x u≤x t := hi (mem_range_self _)
  have ls : IsLocalMin x s := Eventually.of_forall l
  have ht : IsLocalMax x t := Eventually.of_forall a
  refine ⟨x s,x t,?_,critical ax free e nz ls.deriv_eq_zero,
    critical ax free e nz ht.deriv_eq_zero⟩
  intro eq
  exact free s (Eventually.of_forall fun u => le_antisymm ((a u).trans_eq eq.symm) (l u))

open Time0s Time0t EndW0r CommonTB
open CommonTF (Clock eps Local)

variable {χ c p w a b f : ℝ} {i : ℂ}

theorem impossible {s t x : ℝ} (n : χ≠0) (na : x≠0) (eq : b=2*p*w+6*x*χ)
    (dt : s≠t)
    (h0 : s^2-2*p*s-a=0 ∧ w^2*s^2+2*w*b*s= -4*χ^2*x^2)
    (h1 : t^2-2*p*t-a=0 ∧ w^2*t^2+2*w*b*t= -4*χ^2*x^2) : False := by
  subst b
  have u : (s-t)*(s+t-2*p)=0 := by linear_combination h0.1-h1.1
  have v : (s-t)*(w^2*(s+t)+2*w*(2*p*w+6*x*χ))=0 := by linear_combination h0.2-h1.2
  have k := (mul_eq_zero.mp u).resolve_left (sub_ne_zero.mpr dt)
  have l := (mul_eq_zero.mp v).resolve_left (sub_ne_zero.mpr dt)
  have nw : w≠0 := by
    intro z
    have r : (2*χ*x)^2=0 := by
      have s0 := h0.2
      rw [z] at s0
      linear_combination s0
    exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero two_ne_zero n) na) r
  have z : 6*w*(p*w+2*x*χ)=0 := by linear_combination l-w^2*k
  have m := (mul_eq_zero.mp z).resolve_left (mul_ne_zero (by norm_num) nw)
  have y : (w*(s-p))^2=0 := by
    linear_combination h0.2+(p*w-2*x*χ-6*s*w)*m
  have r := (mul_eq_zero.mp (sq_eq_zero_iff.mp y)).resolve_left nw
  exact dt (by linarith)

end CommonTJ
end QSR.Integration.Ord.AxisField.Lower
