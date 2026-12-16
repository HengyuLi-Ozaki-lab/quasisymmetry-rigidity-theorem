import PhaseTn
import ZeroTn
import FinalHd
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.LinearTk
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x FastGe
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 24000000
set_option maxRecDepth 70000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {r : Remaining} {w t S U V₀ : ℂ}
variable {b θ μ G : ℝ}

theorem relation {A L C Y : ℝ}
    (e : energy h r=realInclusion C)
    (a : A=m.a*m.b) (law : δ (P h)^2+q68 h*P h^2-realInclusion L*P h=realInclusion Y) :
    P h^2-realInclusion (alpha m r)*U₀ h-realInclusion ((L-lin m r)/A)*P h=
      realInclusion ((Y-C)/A) := by
  have n : realInclusion A≠0 := (map_ne_zero realInclusion).mpr (a.symm ▸ m.laws.elliptic.ne')
  unfold energy at e
  rw [←show realInclusion A=q68 h by rw [a,q_real h]] at law e
  rw [map_div₀,map_div₀,map_sub,map_sub]
  field_simp
  linear_combination law-e

theorem Setup.joined (s : Setup h r) (p : Transcendental ℂ (k h)) (hb : Speed m r b)
    (g : MassLaw h r θ) :
    ∃ β γ : ℝ, P h^2-realInclusion (alpha m r)*U₀ h-realInclusion β*P h=realInclusion γ := by
  obtain ⟨fin,μ,C,d,e⟩ := s.whole hb g
  obtain ⟨O,co,out⟩ := place_over_field ℂ p
  obtain ⟨_,_,_,_,_,z⟩ := s.pol O co out
  let G := b-2*(m.a*m.b)
  have j : Joint h r b θ μ G := ⟨hb,rfl,g,d⟩
  by_cases h₀ : G=0
  · rw [h₀] at j
    exact z.singular j
  obtain ⟨Y,a⟩ := s.phase_law j fin
  have l := first_order h₀ a
  have f := MotionHd.remove z.transc l
  rw [f,map_zero,zero_mul,sub_zero] at l
  exact ⟨_,_,relation e (A:=m.a*m.b) rfl l⟩

end QSR.Integration.Ord.AxisField.Lower.LinearTk
