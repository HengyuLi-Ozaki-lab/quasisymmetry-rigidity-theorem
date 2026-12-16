import Witness171
import FinalAF
import Closed1H
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxRecDepth 180000
set_option maxHeartbeats 64000000

theorem witness172 : ¬ Witness80 1 := by
  intro w
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,mag,qs,sec,rows,sel,tw,fin,prev,_,O,base,st,g,b⟩ := witness171 w
  rcases b with ⟨T,v⟩ | ⟨co,x,y,d,t,a,v⟩
  · exact Bounded1.Next.noMatch r rows tw prev base st g.1.1.1 v
  · exact LastAF.noEqual r rows st g.1.1.1 a v

theorem conjectureA_iff_exclusion172 : QSR.Target.ConjectureA ↔ ¬ Witness80 0 := by
  rw [conjectureA_iff_exclusions170]
  exact ⟨fun y => y.1,fun y => ⟨y,witness172⟩⟩

theorem counterexample_iff_general172 : (¬ QSR.Target.ConjectureA) ↔ Witness80 0 := by
  rw [conjectureA_iff_exclusion172,not_not]

end QSR.Integration
