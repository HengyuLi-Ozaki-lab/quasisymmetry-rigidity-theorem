import JetsBase68
import Raw68
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 270000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K}

theorem slots68 (co : ConstantsIn O) (small : Reduces O (k h)⁻¹ 0) (ww : W h ∈ O)
    (reg : ∀ z ∈ intrinsic h, δ z / z ∈ O) :
    ∀ i : ℕ, i < 36 → (k h)⁻¹ ^ wt68 i * symbol55 h r i ∈ O := by
  have kjet (n : ℕ) : (k h)⁻¹ ^ 1 * δ^[n] (k h) ∈ O := by
    rw [pow_one]
    exact normalized_k68 h reg n
  have jjet (n : ℕ) : (k h)⁻¹ ^ 0 * δ^[n] (j h) ∈ O :=
    O.toSubring.mul_mem (O.pow_mem (Fast.as_member small) 0) (normalized_j68 h co ww reg n)
  have re (z : ℝ) : (k h)⁻¹ ^ 0 * realInclusion z ∈ O := by
    rw [pow_zero,one_mul]
    exact co _
  intro i hi
  interval_cases i
  · exact kjet 0
  · exact jjet 0
  · exact re m.a
  · exact re m.b
  · exact re m.lam
  · exact re r.K₀
  · exact re (r.p₂ 0)
  · exact re (r.p₂ 1)
  · exact re (r.p₂ 2)
  · exact re (r.m₂ 0)
  · exact re (r.m₂ 1)
  · exact re (r.m₂ 2)
  · exact re (r.f₃ 0)
  · exact re (r.f₃ 1)
  · exact re (r.f₃ 2)
  · exact re (r.f₃ 3)
  · exact re r.n₂
  · exact kjet 1
  · exact kjet 2
  · exact kjet 3
  · exact kjet 4
  · exact kjet 5
  · exact kjet 6
  · exact jjet 1
  · exact jjet 2
  · exact jjet 3
  · exact jjet 4
  · exact jjet 5
  · exact jjet 6
  · exact re r.C₂
  · exact re (r.m₃ 0)
  · exact re (r.m₃ 1)
  · exact re (r.m₃ 2)
  · exact re (r.m₃ 3)
  · exact kjet 7
  · exact jjet 7

end QSR.Integration.Ord.AxisField.Lower

