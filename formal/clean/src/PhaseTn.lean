import LeadingTn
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

noncomputable def phase (h : Ready u m) (G l d : ℝ) :=
  realInclusion G*(δ (P h)^2+q68 h*P h^2)-realInclusion l*P h-realInclusion d*δ (P h)

theorem First.phase_int (g : First h r O w t S U V₀) (j : Joint h r b θ μ G) :
    phase h G (b*(alpha m r-4*(m.a*m.b)*θ)) (-(4*(m.a*m.b)*μ))∈O := by
  have cc (a : ℝ) : realInclusion a∈O := g.site.co _
  have z := g.jointRate j
  have a := O.toSubring.mul_mem (show k h*_∈O from z) g.overK
  have v := O.toSubring.mul_mem (cc G) (O.toSubring.pow_mem g.remV 2)
  have d := O.toSubring.mul_mem (cc (4*(m.a*m.b)*μ)) g.remV
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  convert O.toSubring.add_mem (O.toSubring.add_mem a v) d using 1
  unfold phase
  rw [map_neg,mul_assoc (k h),mul_left_comm (k h),mul_div_cancel₀ _ nk]
  linear_combination realInclusion G*P h^2*g.squareW

theorem phase_real (h : Ready u m) (G l d : ℝ) :
    conjugateK (phase h G l d)=phase h G l d := by
  simp only [phase,map_mul,map_add,map_sub,map_pow,realQ,conjR0h,realP,conjugateK_delta]

theorem Setup.phase_law (s : Setup h r) (j : Joint h r b θ μ G)
    (fin : ∀ O : ValuationSubring K, ConstantsIn O → k h∈O → δ (P h)∈O) :
    ∃ C : ℝ, phase h G (b*(alpha m r-4*(m.a*m.b)*θ)) (-(4*(m.a*m.b)*μ))=realInclusion C := by
  apply real_of_regular (phase_real _ _ _ _)
  intro O co
  by_cases ik : k h∈O
  · have cc (a : ℝ) : realInclusion a∈O := co _
    have v := fin O co ik
    have a := (s.fin O co ik).1
    exact O.toSubring.sub_mem (O.toSubring.sub_mem
      (O.toSubring.mul_mem (cc _) (O.toSubring.add_mem (O.toSubring.pow_mem v 2)
        (O.toSubring.mul_mem (c_mem h co) (O.toSubring.pow_mem a 2))))
      (O.toSubring.mul_mem (cc _) a)) (O.toSubring.mul_mem (cc _) v)
  obtain ⟨_,_,_,_,_,g⟩ := s.pol O co ik
  exact g.phase_int j

theorem first_order {G l d C : ℝ} (ng : G≠0) (law : phase h G l d=realInclusion C) :
    δ (P h)^2+q68 h*P h^2-realInclusion (l/G)*P h-realInclusion (d/G)*δ (P h)=realInclusion (C/G) := by
  have n : realInclusion G≠0 := (map_ne_zero realInclusion).mpr ng
  unfold phase at law
  rw [map_div₀,map_div₀,map_div₀]
  field_simp
  linear_combination law
end QSR.Integration.Ord.AxisField.Lower.LinearTk
