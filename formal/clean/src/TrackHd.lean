import Witness189
import PhysicalTJ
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
variable {h : Ready u m}

noncomputable def trace (m : Mark Ω B Ψ) : ℝ → ℝ :=
  fun s => (Pivot.k m s)^2 * (m.a*m.b + (Pivot.W m s)^2) + m.a^2/(Pivot.k m s)^2

theorem regular (h : Ready u m) : ∀ t, AnalyticAt ℝ (trace m) t := by
  intro t
  have k := (h.analytic t).2.1
  have w := (h.analytic t).2.2.2.1
  exact ((k.pow 2).mul (analyticAt_const.add (w.pow 2))).add
    (analyticAt_const.div (k.pow 2) (pow_ne_zero 2 (Pivot.positive h t).ne'))

theorem periodic (h : Ready u m) : ∃ t, t≠0 ∧ Function.Periodic (trace m) t := by
  obtain ⟨t,pos,p⟩ := h.periodic
  have k : Function.Periodic (Pivot.k m) t := p.comp _
  have w : Function.Periodic (Pivot.W m) t := p.comp _
  refine ⟨t,pos.ne',fun s => ?_⟩
  unfold trace
  rw [k s,w s]

theorem inField (h : Ready u m) : inc (lift (trace m) (regular h)) = P h := by
  let a := algebraMap ℂ R (m.a:ℂ)
  let b := algebraMap ℂ R (m.b:ℂ)
  have inv : lift (trace m) (regular h)*(curvature h)^2 =
      (curvature h)^4*(a*b+(scaled h)^2)+a^2 := by
    apply Subtype.ext
    funext t
    change ((trace m t:ℝ):ℂ)*(Pivot.k m t:ℂ)^2 =
      (Pivot.k m t:ℂ)^4*((m.a:ℂ)*(m.b:ℂ)+(Pivot.W m t:ℂ)^2)+(m.a:ℂ)^2
    unfold trace
    push_cast
    have n : (Pivot.k m t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Pivot.positive h t).ne'
    rw [add_mul,div_mul_cancel₀ _ (pow_ne_zero 2 n)]
    ring
  have eq := congrArg inc inv
  unfold a b at eq
  simp only [map_add,map_mul,map_pow,inc.commutes] at eq
  change inc (lift (trace m) (regular h))*k h^2 = k h^4*(q68 h+W h^2)+(realInclusion m.a)^2 at eq
  rw [P_expand]
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  apply mul_right_cancel₀ (pow_ne_zero 2 nk)
  unfold U₀
  rw [add_mul,div_mul_cancel₀ _ (pow_ne_zero 2 nk),eq]
  ring

theorem free (tr : Transcendental ℂ (P h)) :
    ∀ s, ¬(∀ᶠ t in 𝓝 s, trace m t = trace m s) := by
  intro s q
  have t : lift (trace m) (regular h) = algebraMap ℂ R (trace m s:ℂ) := by
    apply AxisField.unique (s:=s)
    filter_upwards [q] with u h
    exact congrArg Complex.ofReal h
  have e := inField h
  rw [t,inc.commutes] at e
  rw [← e] at tr
  exact tr (isAlgebraic_algebraMap (A:=K) (trace m s:ℂ))

end QSR.Integration.Ord.AxisField.Lower.MotionHd
