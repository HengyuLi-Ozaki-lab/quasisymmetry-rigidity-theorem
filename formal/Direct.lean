import FinalUc

/- A second assembly, with Witness197 unavailable. This is a check on coverage
and direction. The seven exclusions are the same mathematical derivations. -/
open QSR.Integration

theorem ReviewFinal.direct : QSR.Target.ConjectureA := by
  refine conjectureA_iff_exclusions80.mpr
    ⟨?_, witness172, witness170, not_radial93, no_four158, not_line82, not_rotating81⟩
  intro w
  obtain ⟨_,_,_,_,_,_,_,_,_,_,last⟩ := witness196 w
  exact reject196 last

set_option pp.explicit true
#print QSR.Integration.Exclusions80
#check @QSR.Integration.conjectureA_iff_exclusions80
#check @QSR.Integration.witness196
#check @QSR.Integration.reject196
#check @QSR.Integration.witness172
#check @QSR.Integration.witness170
#check @QSR.Integration.not_radial93
#check @QSR.Integration.no_four158
#check @QSR.Integration.not_line82
#check @QSR.Integration.not_rotating81
#check @ReviewFinal.direct
#print axioms ReviewFinal.direct
#print axioms QSR.Integration.conjectureA_iff_exclusions80
#print axioms QSR.Integration.witness196
#print axioms QSR.Integration.reject196
#print axioms QSR.Integration.witness172
#print axioms QSR.Integration.witness170
#print axioms QSR.Integration.not_radial93
#print axioms QSR.Integration.no_four158
#print axioms QSR.Integration.not_line82
#print axioms QSR.Integration.not_rotating81
