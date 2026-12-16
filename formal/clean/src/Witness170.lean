import Axis170
import FinalBH

noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxRecDepth 180000

theorem witness170 : ¬ Witness80 2 := by
  intro w
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,t⟩ := witness169 w
  obtain ⟨O,σ,g,a⟩ := from169 h r rows t
  exact OriginAS.ExactBH.impossible g a

theorem conjectureA_iff_exclusions170 : QSR.Target.ConjectureA ↔
    (¬ Witness80 0 ∧ ¬ Witness80 1) := by
  rw [conjectureA_iff_exclusions158]
  exact ⟨fun ⟨a,b,_⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨a,b,witness170⟩⟩

theorem counterexample_iff_general170 : (¬ QSR.Target.ConjectureA) ↔
    ∃ i : Fin 7, (i=0 ∨ i=1) ∧ Witness80 i := by
  rw [counterexample_iff_general158]
  constructor
  · rintro ⟨i,h,w⟩
    have k : i≠2 := by rintro rfl; exact witness170 w
    exact ⟨i,by omega,w⟩
  rintro ⟨i,h,w⟩
  exact ⟨i,by omega,w⟩

end QSR.Integration
