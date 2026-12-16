import CheckB82
import CheckRest82
import Exclude82
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

theorem not_line82 : ¬ Witness80 5 := by
  rintro ⟨Ω,B,p,ψ,u,_,_,_,m,r,h,_,rows,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,sel⟩
  exact no_selected_five82 h r rows
    ⟨support82P0,support82P1,support82P2,support82H0,support82G0,support82G1,support82B0⟩ sel

def Exclusions82 : Prop :=
  ¬ Witness80 0 ∧ ¬ Witness80 1 ∧ ¬ Witness80 2 ∧ ¬ Witness80 3 ∧ ¬ Witness80 4

theorem conjectureA_iff_exclusions82 : QSR.Target.ConjectureA ↔ Exclusions82 := by
  rw [conjectureA_iff_exclusions81]
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,_⟩
    exact ⟨h0,h1,h2,h3,h4⟩
  rintro ⟨h0,h1,h2,h3,h4⟩
  exact ⟨h0,h1,h2,h3,h4,not_line82⟩

theorem counterexample_iff_general82 : (¬ QSR.Target.ConjectureA) ↔
    ∃ i : Fin 7, i ≠ 6 ∧ i ≠ 5 ∧ Witness80 i := by
  rw [counterexample_iff_general81]
  constructor
  · rintro ⟨i,h6,wi⟩
    refine ⟨i,h6,?_,wi⟩
    rintro rfl
    exact not_line82 wi
  rintro ⟨i,h6,_,wi⟩
  exact ⟨i,h6,wi⟩

end QSR.Integration
