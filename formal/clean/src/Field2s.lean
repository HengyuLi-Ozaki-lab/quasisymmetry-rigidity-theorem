import Match2s
import Check2s

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 24000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

namespace PackT.Scale2s

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m}

theorem correct2s (r : Remaining) (rows : FieldRows h r) :
    Correct (symbolW0q h r) 0 dU0 ∧ Correct (symbolW0q h r) 0 dU1 ∧
    Correct (symbolW0q h r) 0 h2s ∧
    Correct (symbolW0q h r) (readW0q h r rhs2o) f2s := by
  refine ⟨FaceZ.cached r rows 4,FaceZ.cached r rows 3,?_,?_⟩
  · rw [← matchH2s]
    exact FaceZ.correctShift r rows 2
  · rw [← matchF2s]
    exact runCode_spec h r rhs2o

theorem val2s (r : Remaining) (rows : FieldRows h r) (e : K) :
    let L := normalized (symbolW0q h r) e
    L 4 dU0 = 0 ∧ L 5 dU1 = 0 ∧ L 5 h2s = 0 ∧
    L 9 f2s = (e*k h^2)^5 * (realInclusion m.a)^3 * e^9 * readW0q h r rhs2o := by
  obtain ⟨r₁,r₂,r₃,r₄⟩ := correct2s r rows
  have nz := basis_ne h r
  have ra := acceptR
  have da := acceptD
  have ha := acceptH
  have fa := acceptF
  unfold accepted at ra da ha fa
  refine ⟨(normalized_eq e 4 r₁ nz (Bool.and_eq_true_iff.mp ra).1).trans (mul_zero _),
    (normalized_eq e 5 r₂ nz (Bool.and_eq_true_iff.mp da).1).trans (mul_zero _),
    (normalized_eq e 5 r₃ nz (Bool.and_eq_true_iff.mp ha).1).trans (mul_zero _),?_⟩
  refine (normalized_eq e 9 r₄ nz (Bool.and_eq_true_iff.mp fa).1).trans ?_
  change (↑(1:ℕ):K) * (e*k h^2)^5 * (realInclusion m.a)^3 * e^9 * readW0q h r rhs2o = _
  rw [Nat.cast_one,one_mul]

end PackT.Scale2s
end QSR.Integration.Ord.AxisField.Lower
