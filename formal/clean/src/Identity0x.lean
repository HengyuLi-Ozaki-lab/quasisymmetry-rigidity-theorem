import Tangent0x
import Moving0x
import Constant0x

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Spectrum0x
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}

def Boundary (h : Ready u m) : Prop :=
  (∀ O : ValuationSubring K, ConstantsIn O → k h∉O → X h∈O ∧ torque h∈O) ∧
  (∀ O : ValuationSubring K, ConstantsIn O → k h∈O → mass h∈O) ∧
  (∀ O : ValuationSubring K, ConstantsIn O → Reduces O (k h) 0 → mass h∈O → Z₀ h∈O)

def Spectrum (h : Ready u m) (r : Remaining) : Prop :=
  Tangent h r ∧
  (∀ O : ValuationSubring K, ConstantsIn O → k h∉O → (P h∈O ↔ X h∈O ∧ torque h∈O)) ∧
  (∀ O : ValuationSubring K, ConstantsIn O → k h∈O → (P h∈O ↔ Z₀ h∈O)) ∧
  (Boundary h ↔ ∃ c : ℝ, P h=realInclusion c ∧
    (mass h)^2=realInclusion c*U₀ h-q68 h*(U₀ h)^2-(realInclusion m.a)^2)

theorem spectrum {r : Remaining} (rows : FieldRows h r) (ends : EndsW0j h)
    (modes : Fast0w.Modes h r) : Spectrum h r := by
  have td := tangent modes
  have pole (O : ValuationSubring K) (co : ConstantsIn O) (out : k h∉O) :
      P h∈O ↔ X h∈O ∧ torque h∈O := by
    constructor
    · intro ip
      have ix := pole_tangent rows ends co out ip
      exact ⟨ix,(tangent_iff td co out ix).mp ip⟩
    · exact fun j => (tangent_iff td co out j.1).mpr j.2
  refine ⟨td,pole,fun _ => Z_iff,?_⟩
  constructor
  · rintro ⟨p,s,z⟩
    apply conicConstant
    intro O co
    by_cases ik : k h∈O
    · have iy := s O co ik
      by_cases iu : (k h)⁻¹∈O
      · exact unit_regular co ik iu iy
      have nk : k h≠0 := inc_ne (curvature_nonzero h)
      exact (Z_iff co ik).mpr (z O co ((small_iff nk).mpr iu) iy)
    exact (pole O co ik).mpr (p O co ik)
  · rintro ⟨c,cp,_⟩
    have reg (O : ValuationSubring K) (co : ConstantsIn O) : P h∈O := by
      rw [cp]
      exact as_member (co.specialize (c:ℂ))
    exact ⟨fun O co out => (pole O co out).mp (reg O co),
      fun O co ik => mass_mem_of_regular co ik (reg O co),
      fun O co sk _ => (Z_iff co (as_member sk)).mp (reg O co)⟩

end QSR.Integration.Ord.AxisField.Lower.Spectrum0x
