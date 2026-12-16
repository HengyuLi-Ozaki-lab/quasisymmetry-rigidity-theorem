import AlgebraHc
import MonotoneHc
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.MotionHc
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT Spectrum0x Time0s Time0t EndW0r FaceZ LinearTk 
open Set Filter
open scoped Topology
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 24000000
set_option maxRecDepth 70000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ p : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {r : Remaining} {c₀ θ : ℝ}

noncomputable def scalar (m : Mark Ω B Ψ) (c₀ θ : ℝ) : ℝ → ℝ :=
  fun s => 2*(Pivot.k m s)^2*(MotionHd.trace m s+2*θ)+c₀*(2*((Pivot.k m s)^2*Pivot.W m s)+c₀)

theorem analytic (h : Ready u m) (c₀ θ : ℝ) : ∀ s, AnalyticAt ℝ (scalar m c₀ θ) s := by
  intro s
  have ak := (h.analytic s).2.1
  have aw := (h.analytic s).2.2.2.1
  have ap := MotionHd.regular h s
  exact ((analyticAt_const.mul (ak.pow 2)).mul (ap.add analyticAt_const)).add
    (analyticAt_const.mul ((analyticAt_const.mul ((ak.pow 2).mul aw)).add analyticAt_const))

theorem scalar_in (h : Ready u m) (c₀ θ : ℝ) :
    inc (lift (scalar m c₀ θ) (analytic h c₀ θ)) = top h c₀ θ := by
  let j := fun t : ℝ => algebraMap ℂ R (t:ℂ)
  have e : lift (scalar m c₀ θ) (analytic h c₀ θ) =
      2*curvature h^2*(lift (MotionHd.trace m) (MotionHd.regular h)+2*j θ)+
        j c₀*(2*(curvature h^2*scaled h)+j c₀) := by
    apply Subtype.ext
    funext s
    change ((scalar m c₀ θ s:ℝ):ℂ) =
      2*(Pivot.k m s:ℂ)^2*((MotionHd.trace m s:ℂ)+2*(θ:ℂ))+
        (c₀:ℂ)*(2*((Pivot.k m s:ℂ)^2*(Pivot.W m s:ℂ))+(c₀:ℂ))
    unfold scalar
    push_cast
    rfl
  unfold j at e
  simp only [e,map_mul,map_pow,map_ofNat,map_add,inc.commutes,MotionHd.inField h]
  rfl

theorem scalar_rate (defD : pred h=realInclusion c₀)
    (massD : δ (mass h)= -2*q68 h*U₀ h+realInclusion (3/2)*P h+realInclusion θ) (s : ℝ) :
    Pivot.k m s*deriv (scalar m c₀ θ) s-3*scalar m c₀ θ s*deriv (Pivot.k m) s =
      -6*c₀*Pivot.k m s*(deriv (Pivot.k m) s)^2 := by
  let y := lift (scalar m c₀ θ) (analytic h c₀ θ)
  let x := curvature h
  have p : x*D y - 3*y*D x = -6*algebraMap ℂ R (c₀:ℂ)*x*(D x)^2 := by
    apply inc_injective
    unfold y x
    simp only [map_sub,map_mul,map_pow,map_neg,map_ofNat,inc.commutes,←δ_inc,scalar_in h c₀ θ]
    exact core defD massD
  have q := congrArg (value s) p
  unfold x y curvature at q
  have eval (u : ℝ → ℝ) (g : ∀ t, AnalyticAt ℝ u t) :
      value s (lift u g) = (u s:ℂ) := rfl
  have alg (u : ℂ) : value s (algebraMap ℂ R u) = u := rfl
  simp only [map_sub,map_mul,map_pow,map_neg,map_ofNat,deriv_lift,eval,alg] at q
  apply Complex.ofReal_injective
  push_cast
  exact q

theorem zero (tr : Transcendental ℂ (k h)) (defD : pred h=realInclusion c₀)
    (massD : δ (mass h)= -2*q68 h*U₀ h+realInclusion (3/2)*P h+realInclusion θ) : c₀=0 := by
  by_contra ne
  obtain ⟨d,pd,period⟩ := h.periodic
  have pk : Function.Periodic (Pivot.k m) d := period.comp _
  have pw : Function.Periodic (Pivot.W m) d := period.comp _
  have pz : Function.Periodic (scalar m c₀ θ) d := by
    intro s
    unfold scalar MotionHd.trace
    rw [pk s,pw s]
  have dk : Differentiable ℝ (Pivot.k m) := fun s => (h.analytic s).2.1.differentiableAt
  have dz : Differentiable ℝ (scalar m c₀ θ) := fun s => (analytic h c₀ θ s).differentiableAt
  have ck := periodic_stop pd pk pz dk dz (Pivot.positive h) (scalar_rate defD massD) ne
  have e : curvature h = algebraMap ℂ R (Pivot.k m 0:ℂ) := by
    apply Subtype.ext
    funext s
    exact congrArg Complex.ofReal (congrFun ck s)
  have r : k h = algebraMap ℂ K (Pivot.k m 0:ℂ) := by
    change inc (curvature h) = _
    rw [e,inc.commutes]
  rw [r] at tr
  exact tr (isAlgebraic_algebraMap (A:=K) (Pivot.k m 0:ℂ))

end QSR.Integration.Ord.AxisField.Lower.MotionHc
