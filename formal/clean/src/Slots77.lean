import Cost77
import Slots70

/-! If t² X vanishes at the pole, every differentiated curvature
slot has zero residue after replacing its first scale η by t². -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

theorem slots77 {w v : ResidueField O} (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (sx : Reduces O ((k h)⁻¹^2*X h) 0) :
    ∀ i : ℕ, i < 36 →
      (k h)⁻¹ ^ wt77 i * η ^ speed77 i * symbol55 h r i ∈ O ∧
      (mark77 i = true →
        Reduces O ((k h)⁻¹ ^ wt77 i * η ^ speed77 i * symbol55 h r i) 0) := by
  have tiny : Reduces O ((k h)⁻¹^3*δ (k h)) 0 := by
    convert sx using 1
    rw [X,div_eq_mul_inv]
    ring
  have jet (n : ℕ) : Reduces O ((k h)⁻¹^3*η^n*δ^[n+1] (k h)) 0 := by
    rw [Function.iterate_succ_apply]
    by_cases nz : δ (k h) = 0
    · rw [nz,Function.iterate_fixed (map_zero δ),mul_zero]
      exact Reduces.zero O
    have mem : δ (k h) ∈ intrinsic h := (seeds δ _ _ 1).1
    have q := tiny.mul (Reduces.self (⟨_,g.jets _ mem n⟩ : O))
    dsimp only at q
    rwa [mul_assoc _ (δ (k h)),mul_div_cancel₀ _ nz,← mul_assoc,zero_mul] at q
  intro i hi
  by_cases mark : mark77 i = true
  · have zero : Reduces O ((k h)⁻¹ ^ wt77 i * η ^ speed77 i * symbol55 h r i) 0 := by
      simp only [mark77,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at mark
      rcases mark with ⟨lo,up⟩|rfl
      · interval_cases i
        · exact jet 0
        · exact jet 1
        · exact jet 2
        · exact jet 3
        · exact jet 4
        · exact jet 5
      · exact jet 6
    exact ⟨as_member zero,fun _ => zero⟩
  · refine ⟨?_,fun bad => (mark bad).elim⟩
    rw [wt77,speed77,if_neg mark,if_neg mark]
    exact slots70 h r co st g (as_member hw) (as_member hu) i hi

end QSR.Integration.Ord.AxisField.Lower
