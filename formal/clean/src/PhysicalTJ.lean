import LocalTJ
import ExtremeTJ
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

set_option maxHeartbeats 2200000
open Set Filter
open scoped Topology

noncomputable def track (m : Mark Ω B Ψ) : ℝ → ℝ := fun s => (Pivot.k m s)^2

theorem regularTrack (h : Ready u m) : ∀ t, AnalyticAt ℝ (track m) t :=
  fun t => ((h.analytic t).2.1).pow 2

theorem inField (h : Ready u m) : inc (lift (track m) (regularTrack h)) = U₀ h := by
  have x : lift (track m) (regularTrack h) = (curvature h)^2 := by
    apply Subtype.ext
    funext s
    change ((Pivot.k m s^2:ℝ):ℂ)=(Pivot.k m s:ℂ)^2
    rw [Complex.ofReal_pow]
  rw [x,map_pow]
  rfl

theorem freeTrack (e : ∃ O, JointPoleW0l h O) :
    ∀ s, ¬(∀ᶠ t in 𝓝 s, track m t=track m s) := by
  intro s q
  obtain ⟨O,co,out,_⟩ := e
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

theorem clockTrack (h : Ready u m) :
    ∃ t, t≠0 ∧ Function.Periodic (track m) t := by
  obtain ⟨t,pos,p⟩ := h.periodic
  have v : Function.Periodic (Pivot.k m) t := p.comp _
  exact ⟨t,pos.ne',fun s => congrArg (fun z : ℝ => z^2) (v s)⟩

theorem lawTrack (h : Ready u m) (u : phase h χ p w a b=realInclusion f) :
    Ellipse (track m) χ p w a b f := by
  let x := lift (track m) (regularTrack h)
  let j := fun t : ℝ => algebraMap ℂ R (t:ℂ)
  have e : (j χ*D x+x^2-2*j p*x-j a)^2+(j w)^2*x^2+2*j w*j b*x=j f := by
    apply inc_injective
    unfold j x
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,inc.commutes,←δ_inc,inField h]
    exact u
  intro t
  have q := congrArg (value t) e
  unfold j x at q
  have eval (u : ℝ → ℝ) (g : ∀ t, AnalyticAt ℝ u t) :
      value t (lift u g) = (u t:ℂ) := rfl
  have alg (u : ℂ) : value t (algebraMap ℂ R u) = u := rfl
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,deriv_lift,eval,alg] at q
  apply Complex.ofReal_injective
  push_cast
  exact q

theorem realStop (e : ∃ O, JointPoleW0l h O) (n : χ≠0)
    (law : phase h χ p w a (C1 m χ p w)=realInclusion (-4*χ^2*m.a^2)) : False := by
  obtain ⟨s,t,z,u,v⟩ := ends (regularTrack h) (freeTrack e) (clockTrack h) (lawTrack h law) n
  exact impossible n m.a_ne rfl z u v

end CommonTJ
end QSR.Integration.Ord.AxisField.Lower
