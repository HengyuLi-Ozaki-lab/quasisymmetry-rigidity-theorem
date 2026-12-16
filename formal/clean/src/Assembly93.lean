import CheckA93
import CheckB93
import CheckC93
import Close93
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

theorem radial_certificates93 : Tests93 :=
  ⟨support93G0,support93G1,support93G2,support93G3⟩

theorem not_radial93 : ¬ Witness80 3 := by
  rintro ⟨Ω,B,p,ψ,u,_,_,_,m,r,h,_,rows,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,sel⟩
  exact radial_test93 h r radial_certificates93 rows sel

def Exclusions93 : Prop :=
  ¬ Witness80 0 ∧ ¬ Witness80 1 ∧ ¬ Witness80 2 ∧ ¬ Witness80 4

theorem conjectureA_iff_exclusions93 : QSR.Target.ConjectureA ↔ Exclusions93 := by
  rw [conjectureA_iff_exclusions82]
  constructor
  · rintro ⟨h0,h1,h2,_,h4⟩
    exact ⟨h0,h1,h2,h4⟩
  rintro ⟨h0,h1,h2,h4⟩
  exact ⟨h0,h1,h2,not_radial93,h4⟩

theorem counterexample_iff_general93 : (¬ QSR.Target.ConjectureA) ↔
    ∃ i : Fin 7, (i=0 ∨ i=1 ∨ i=2 ∨ i=4) ∧ Witness80 i := by
  rw [counterexample_iff_general82]
  constructor
  · rintro ⟨i,h6,h5,wi⟩
    have h3 : i ≠ 3 := by rintro rfl; exact not_radial93 wi
    exact ⟨i,by omega,wi⟩
  rintro ⟨i,hi,wi⟩
  exact ⟨i,by omega,by omega,wi⟩

end QSR.Integration
