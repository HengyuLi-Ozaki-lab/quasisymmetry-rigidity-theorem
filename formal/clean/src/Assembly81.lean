import Check81
import Exclude81
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

/-- The rotating fast pole cannot come from a marked original field. -/
theorem not_rotating81 : ¬ Witness80 6 := by
  rintro ⟨Ω,B,p,ψ,u,_,_,_,m,r,h,_,rows,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,sel⟩
  exact no_selected_six81 h r rows check_syn81 sel

def Exclusions81 : Prop :=
  ¬ Witness80 0 ∧ ¬ Witness80 1 ∧ ¬ Witness80 2 ∧ ¬ Witness80 3 ∧
  ¬ Witness80 4 ∧ ¬ Witness80 5

theorem conjectureA_iff_exclusions81 : QSR.Target.ConjectureA ↔ Exclusions81 := by
  rw [conjectureA_iff_exclusions80]
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,_⟩
    exact ⟨h0,h1,h2,h3,h4,h5⟩
  rintro ⟨h0,h1,h2,h3,h4,h5⟩
  exact ⟨h0,h1,h2,h3,h4,h5,not_rotating81⟩

theorem counterexample_iff_general81 : (¬ QSR.Target.ConjectureA) ↔
    ∃ i : Fin 7, i ≠ 6 ∧ Witness80 i := by
  rw [counterexample_iff_general80]
  constructor
  · rintro ⟨i,wi⟩
    refine ⟨i,?_,wi⟩
    rintro rfl
    exact not_rotating81 wi
  rintro ⟨i,_,wi⟩
  exact ⟨i,wi⟩

end QSR.Integration
