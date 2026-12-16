import TrackHd
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.MotionHd
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT Spectrum0x Time0t
open Set Filter
open scoped Topology
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 15000000
set_option maxRecDepth 50000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {L M C : ℝ}

theorem eliminate {x : ℝ → ℝ} {c : ℝ} (ax : ∀ s, AnalyticAt ℝ x s)
    (fr : ∀ s, ¬(∀ᶠ t in 𝓝 s, x t = x s))
    (per : ∃ t, t≠0 ∧ Function.Periodic x t)
    (eq : ∀ t, (deriv x t)^2 + c*(x t)^2 - L*x t - M*deriv x t = C) : M=0 := by
  obtain ⟨u,nu,pu⟩ := per
  have dx : Differentiable ℝ x := fun t => (ax t).differentiableAt
  have cx := dx.continuous
  have cp := pu.compact_of_continuous nu cx
  obtain ⟨_,⟨s,rfl⟩,lo⟩ := cp.exists_isMinOn (range_nonempty _) continuousOn_id
  have l (t : ℝ) : x s≤x t := lo (mem_range_self _)
  have ls : IsLocalMin x s := Eventually.of_forall l
  have z := ls.deriv_eq_zero
  have es := eq s
  rw [z] at es
  by_contra nz
  have cdx : Continuous (deriv x) := continuous_iff_continuousAt.mpr
    fun t => (ax t).deriv.continuousAt
  let A := fun t => deriv x t - M
  let D := fun t => c*(x t+x s)-L
  have ca : Continuous A := cdx.sub continuous_const
  have cd : Continuous D := (continuous_const.mul (cx.add continuous_const)).sub continuous_const
  have na : A s ≠ 0 := by simpa only [A,z,zero_sub,neg_ne_zero] using nz
  apply fr s
  apply CommonTJ.flat dx ca cd na
  intro t
  unfold A D
  linear_combination eq t - es

theorem remove (tr : Transcendental ℂ (P h))
    (law : (δ (P h))^2+q68 h*(P h)^2-realInclusion L*P h-realInclusion M*δ (P h)=realInclusion C) :
    M=0 := by
  let x := lift (trace m) (regular h)
  let j := fun t : ℝ => algebraMap ℂ R (t:ℂ)
  have e : (D x)^2+(j m.a*j m.b)*x^2-j L*x-j M*D x=j C := by
    apply inc_injective
    unfold j x
    simp only [map_add,map_sub,map_mul,map_pow,inc.commutes,←δ_inc,inField h]
    exact law
  apply eliminate (c:=m.a*m.b) (L:=L) (C:=C) (regular h) (free tr) (periodic h)
  intro t
  have q := congrArg (value t) e
  unfold j x at q
  have eval (u : ℝ → ℝ) (g : ∀ t, AnalyticAt ℝ u t) :
      value t (lift u g) = (u t:ℂ) := rfl
  have alg (u : ℂ) : value t (algebraMap ℂ R u) = u := rfl
  simp only [map_add,map_sub,map_mul,map_pow,deriv_lift,eval,alg] at q
  apply Complex.ofReal_injective
  push_cast
  exact q

end QSR.Integration.Ord.AxisField.Lower.MotionHd
