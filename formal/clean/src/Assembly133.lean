import Assembly132
import Narrow133
import CompareP133
import CompareH133
import CompareG133
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

theorem certified133 (rows : FieldRows h r) :
    Backed133 h r rowP131 ∧ Backed133 h r rowM131 ∧ Backed133 h r rowN131 := by
  obtain ⟨p,m,n⟩ := vanish132 h r rows
  exact ⟨⟨jetP132,fullP133,2,3,0,3,false,by decide,p,compareP133,tailP133,by decide +kernel⟩,
    ⟨jetH132,fullH133,4,4,1,4,true,by decide,m,compareH133,tailH133,by decide +kernel⟩,
    ⟨jetG132,fullG133,2,5,1,6,false,by decide,n,compareG133,tailG133,by decide +kernel⟩⟩

theorem measured133 (rows : FieldRows h r) (sel : Selected80 h 4) : Surviving133 h r := by
  obtain ⟨p,m,n⟩ := certified133 h r rows
  exact narrow133 h r rows sel p m n

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase

theorem witness_four133 (w : Witness80 4) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
    FieldRows h r ∧ Selected80 h 4 ∧ Surviving133 h r := by
  obtain ⟨Ω,B,p,ψ,u,dom,eq,qs,m,r,h,sec,rows,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,sel⟩ := w
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,measured133 h r rows sel⟩

end QSR.Integration

