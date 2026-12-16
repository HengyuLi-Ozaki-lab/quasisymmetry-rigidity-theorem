import FinishZ
import Transfer2q
import UnconditionalW4o

noncomputable section
namespace QSR.Integration
open QSR.Target Ord Ord.AxisField Ord.AxisField.Lower
set_option maxRecDepth 190000

/-- The two centres in the remaining fast chart are impossible. -/
theorem no_four158 : ¬ Witness80 4 :=
  exclude_fourW4o

def Exclusions158 : Prop := ¬ Witness80 0 ∧ ¬ Witness80 1 ∧ ¬ Witness80 2

theorem conjectureA_iff_exclusions158 : QSR.Target.ConjectureA ↔ Exclusions158 := by
  rw [conjectureA_iff_exclusions93]
  exact ⟨fun ⟨h₀,h₁,h₂,_⟩ => ⟨h₀,h₁,h₂⟩,
    fun ⟨h₀,h₁,h₂⟩ => ⟨h₀,h₁,h₂,no_four158⟩⟩

theorem counterexample_iff_general158 : (¬ QSR.Target.ConjectureA) ↔
    ∃ i : Fin 7, (i=0 ∨ i=1 ∨ i=2) ∧ Witness80 i := by
  rw [counterexample_iff_general93]
  constructor
  · rintro ⟨i,h,w⟩
    have hi : i≠4 := by rintro rfl;exact no_four158 w
    exact ⟨i,by omega,w⟩
  rintro ⟨i,h,w⟩
  exact ⟨i,by omega,w⟩

end QSR.Integration
