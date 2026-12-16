import CombineTJ
import PhysicalTJ
import ZerosTJ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTJ
open FaceZ





open Time0s Time0t EndW0r CommonTB
open CommonTF (Clock eps Local)

variable {χ c p w a b f : ℝ} {i : ℂ}

theorem noWeak (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (modes : Fast0w.Modes h r) (closed : intrinsic h = L h 3)
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1) :
    ¬∃ O, JointPoleW0l h O := by
  intro e
  obtain ⟨χ,c,p,w,a,f,n,g,d⟩ := CommonTJ.conic r rows ends modes closed rank e
  obtain ⟨_,u⟩ := atZero r rows closed rank e g n d
  rw [u] at d
  exact realStop e n d

theorem bounded (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (modes : Fast0w.Modes h r) (closed : intrinsic h = L h 3)
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1) (co : ConstantsIn O)
    (ik : k h∉O) (iw : W h∉O) : X h/k h∈O :=
  Classical.byContradiction fun out => noWeak r rows ends modes closed rank ⟨O,co,ik,iw,out⟩

end CommonTJ
end QSR.Integration.Ord.AxisField.Lower
