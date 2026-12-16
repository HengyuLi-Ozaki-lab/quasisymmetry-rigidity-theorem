import Slots77
import Cost78
import Slots70

/-! The independent reciprocal ε of X normalizes the first curvature
derivative. Every further derivative costs only the common factor η. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

theorem jet_member78 {ε : K} (g : Tangent69 h O η) (hx : ε*X h = 1) (n : ℕ) :
    (k h)⁻¹ ^ 1 * ε ^ 1 * η^n * δ^[n+1] (k h) ∈ O := by
  have normalized : (k h)⁻¹ * ε * δ (k h) = 1 := by
    rw [X,div_eq_mul_inv] at hx
    convert hx using 1
    ring
  rw [pow_one,pow_one,Function.iterate_succ_apply]
  exact mult_jet70 h g (seeds δ _ _ 1).1 (by
    change (k h)⁻¹ * ε * δ (k h) ∈ O
    rw [normalized]
    exact O.one_mem) n

theorem slots78 {w v : ResidueField O} (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    {ε : K} (hx : ε*X h = 1) :
    ∀ i : ℕ, i < 36 →
      (k h)⁻¹ ^ wt68 i * ε ^ count78 i * η ^ speed77 i * symbol55 h r i ∈ O := by
  intro i hi
  by_cases mark : mark77 i = true
  · simp only [mark77,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at mark
    rcases mark with ⟨lo,up⟩|rfl
    · interval_cases i
      · exact jet_member78 h g hx 0
      · exact jet_member78 h g hx 1
      · exact jet_member78 h g hx 2
      · exact jet_member78 h g hx 3
      · exact jet_member78 h g hx 4
      · exact jet_member78 h g hx 5
    · exact jet_member78 h g hx 6
  · rw [count78,speed77,if_neg mark,if_neg mark,pow_zero,mul_one]
    exact slots70 h r co st g (as_member hw) (as_member hu) i hi

theorem kjets78 {ε : K} (g : Tangent69 h O η) (hx : ε*X h = 1) :
    ∃ d f z : ResidueField O,
      Reduces O (ε*η*((k h)⁻¹*δ^[2] (k h))) d ∧
      Reduces O (ε*η^2*((k h)⁻¹*δ^[3] (k h))) f ∧
      Reduces O (ε*η^3*((k h)⁻¹*δ^[4] (k h))) z := by
  have jet (n : ℕ) :
      ∃ a, Reduces O (ε*η^n*((k h)⁻¹*δ^[n+1] (k h))) a := by
    have mem : ε*η^n*((k h)⁻¹*δ^[n+1] (k h)) ∈ O := by
      convert jet_member78 h g hx n using 1
      ring
    exact ⟨_,Reduces.self (⟨_,mem⟩ : O)⟩
  obtain ⟨d,hd⟩ := jet 1
  obtain ⟨f,hf⟩ := jet 2
  obtain ⟨z,hz⟩ := jet 3
  rw [pow_one] at hd
  exact ⟨d,f,z,hd,hf,hz⟩

end QSR.Integration.Ord.AxisField.Lower
