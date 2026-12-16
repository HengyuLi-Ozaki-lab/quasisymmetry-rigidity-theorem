import Assembly50

/-! Remove the two proved curvature pivots from the remaining
velocity-place test. Distinct choices of the third-order residue are
identified in the very same valuation ring. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 230000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

def LastThree (h : Ready u m) {O : ValuationSubring K} (e : O) (r : ResidueField O) : Prop :=
  let E := residue O e
  (∀ i p, CurvJet h e 3 i → CurvJet h e 4 p → Vanish h e 4 →
    ∃ x y z, RowG E r i p x y z) ∧
  (E = 1 → ∀ i p, CurvJet h e 3 i → CurvJet h e 4 p → Vanish h e 5 →
    ∃ q, CurvJet h e 5 q ∧ RowDDP E r i p q) ∧
  (E = 1 → ∀ i p q, CurvJet h e 3 i → CurvJet h e 4 p → CurvJet h e 5 q →
    Vanish h e 5 → ∃ x y z, RowDG E r i p q x y z)

theorem transfer_iff_last_three (h : Ready u m) {O : ValuationSubring K}
    {e : O} {r : ResidueField O}
    (pivots : ∃ i p, CurvJet h e 3 i ∧ CurvJet h e 4 p ∧
      RowP (residue O e) r i ∧ RowDP (residue O e) r i p) :
    ResidueTransfer h e r ↔ LastThree h e r := by
  obtain ⟨i,p,i3,i4,a,b⟩ := pivots
  refine ⟨fun all => all.2.2,fun last => ⟨fun _ => ⟨i,i3,a⟩,?_,last⟩⟩
  intro j j3 _
  have eq : j = i := Reduces.unique j3 i3
  rw [eq]
  exact ⟨p,i4,b⟩

theorem last_three_fail (h : Ready u m) (branch : VelocityThree h) {O : ValuationSubring K}
    (base : ∀ z ∈ Coefficients h, z ∈ O) (out : X h ∉ O) (small : Reduces O (X h)⁻¹ 0)
    {e : O} {r : ResidueField O} (jet : CurvJet h e 2 r)
    (chart : residue O e = 1 ∨ residue O e = 0 ∧ r = 1)
    (pivots : ∃ i p, CurvJet h e 3 i ∧ CurvJet h e 4 p ∧
      RowP (residue O e) r i ∧ RowDP (residue O e) r i p) :
    ¬ LastThree h e r := fun last =>
  speed_failure h branch base out small e r jet chart
    ((transfer_iff_last_three h pivots).mpr last)

theorem zero_g_fail (h : Ready u m) (branch : VelocityThree h) {O : ValuationSubring K}
    (base : ∀ z ∈ Coefficients h, z ∈ O) (out : X h ∉ O) (small : Reduces O (X h)⁻¹ 0)
    {e : O} {r : ResidueField O} (jet : CurvJet h e 2 r)
    (zero : residue O e = 0) (unit : r = 1)
    (pivots : ∃ i p, CurvJet h e 3 i ∧ CurvJet h e 4 p ∧
      RowP (residue O e) r i ∧ RowDP (residue O e) r i p) :
    ¬ (∀ i p, CurvJet h e 3 i → CurvJet h e 4 p → Vanish h e 4 →
      ∃ x y z, RowG (residue O e) r i p x y z) := by
  intro g
  have ne : residue O e ≠ 1 := by rw [zero]; exact zero_ne_one
  exact last_three_fail h branch base out small jet (.inr ⟨zero,unit⟩) pivots
    ⟨g,fun a => (ne a).elim,fun a => (ne a).elim⟩

end QSR.Integration.Ord.AxisField.Lower
