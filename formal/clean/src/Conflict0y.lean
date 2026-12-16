import Tag0y
import FinishGd

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bound0y
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}
variable {r : Remaining}

theorem unit_conflict (rows : FieldRows h r) (ends : EndsW0j h) (td : Tangent h r)
    (co : ConstantsIn O) (out : k h∉O) (ix : X h∈O) (it : torque h∈O)
    {S : ValuationSubring K} (cs : ConstantsIn S) (s : StrongEnd h S)
    {J : ValuationSubring K} (cj : ConstantsIn J) {κ : ResidueField J}
    (yp : mass h∉J) (rk : Reduces J (k h) κ) (nz : κ≠0) : False := by
  have pr := (physical_end r rows ends cs s.1 s.2.1 s.2.2).2.1.1
  obtain ⟨_,_,_,_,v,_⟩ := td O co out ix
  obtain ⟨g,gen⟩ := generator h v.base.closed
  have d := ShearGb.unit_clock gen v.base.rank r rows cj yp rk nz
  obtain ⟨i,ι,f⟩ := ShearGd.origin r rows d
  obtain ⟨_,_,_,_,eq,_⟩ := ShearGd.endpoint r rows f
  exact conflict td co out ix it pr eq

end QSR.Integration.Ord.AxisField.Lower.Bound0y
