import FinalUc

namespace QSR.Integration

theorem witness197 : ¬ Witness80 0 := by
  intro w
  obtain ⟨_,_,_,_,_,_,_,_,_,_,g⟩ := witness196 w
  exact reject196 g

theorem conjectureA : QSR.Target.ConjectureA :=
  conjectureA_iff_exclusion172.mpr witness197

end QSR.Integration
