import ExtremeTN
import GlobalTN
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
namespace CommonTN
open FaceZ





open Time0s Time0t EndW0r
open CommonTJ (track regularTrack inField clockTrack)
open Set Filter
open scoped Topology
variable {c g d j : ℝ}

theorem free (co : ConstantsIn O) (out : k h∉O) :
    ∀ s, ¬(∀ᶠ t in 𝓝 s, track m t=track m s) := by
  intro s q
  have t : lift (track m) (regularTrack h)=algebraMap ℂ R (track m s:ℂ) := by
    apply AxisField.unique (s:=s)
    filter_upwards [q] with u h
    exact congrArg Complex.ofReal h
  have r := inField h
  rw [t,inc.commutes] at r
  have a : k h^2∈O := by
    change U₀ h∈O
    rw [←r]
    exact co _
  have b := (O.mem_or_inv_mem _).resolve_left out
  have k0 : k h≠0 := inc_ne (curvature_nonzero h)
  have w := O.toSubring.mul_mem b a
  rw [pow_two,inv_mul_cancel_left₀ k0] at w
  exact out w

theorem real_pair (h : Ready u m) (nc : c≠0)
    (b : balance h c g=realInclusion d)
    (f : energy h c g=realInclusion j) :
    Pair (track m) (fun t => track m t*Pivot.W m t) c g d j m.a (m.a*m.b) := by
  let x := lift (track m) (regularTrack h)
  let w := scaled h
  let r := fun t : ℝ => algebraMap ℂ R (t:ℂ)
  have h1 : (D x+2*(x*w))^2-4*r c*(r g)^2*x=r d := by
    apply inc_injective
    unfold x r w
    simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,inc.commutes,←δ_inc,inField h]
    exact b
  have h2 : r c*(x*w)^2=x^3-r c*(r g+r m.a*r m.b)*x^2+
      r c*r j*x-r c*(r m.a)^2 := by
    apply inc_injective
    unfold x r w
    simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,inc.commutes,inField h]
    change realInclusion c*(mass h)^2=(U₀ h)^3-
      realInclusion c*(realInclusion g+q68 h)*(U₀ h)^2+
      realInclusion c*realInclusion j*U₀ h-realInclusion c*(realInclusion m.a)^2
    have k : realInclusion c≠0 := (map_ne_zero _).mpr nc
    rw [shape f]
    field_simp
    ring
  intro t
  have p := congrArg (value t) h1
  have q := congrArg (value t) h2
  unfold x r w scaled at p q
  have ev (u : ℝ → ℝ) (g : ∀ t, AnalyticAt ℝ u t) :
      value t (lift u g) = (u t:ℂ) := rfl
  have alg (u : ℂ) : value t (algebraMap ℂ R u) = u := rfl
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,deriv_lift,ev,alg] at p q
  constructor
  · apply Complex.ofReal_injective
    push_cast
    exact p
  have e : c*(track m t*Pivot.W m t)^2=track m t^3-
      c*(g+m.a*m.b)*track m t^2+c*j*track m t-c*m.a^2 := by
    apply Complex.ofReal_injective
    push_cast
    exact q
  field_simp
  linear_combination e

theorem center_law (co : ConstantsIn O) (out : k h∉O) (nc : c≠0)
    (b : balance h c g=realInclusion d)
    (f : energy h c g=realInclusion j) :
    g=0 ∧ δ (U₀ h)= -2*mass h := by
  have cy : Continuous (fun t => track m t*Pivot.W m t) := by
    apply continuous_iff_continuousAt.mpr
    exact fun t => (regularTrack h t).continuousAt.mul (h.analytic t).2.2.2.1.continuousAt
  obtain ⟨z,w⟩ := centered (regularTrack h) cy (free co out) (clockTrack h)
    (real_pair h nc b f) nc
  refine ⟨z,?_⟩
  rw [balance,z,w,map_zero,zero_pow (by decide : 2≠0),mul_zero,zero_mul,sub_zero] at b
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp b)

end CommonTN
end QSR.Integration.Ord.AxisField.Lower
