import TwoPhaseGh
import AssembleGh


noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGh
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf FastGe FastGg FastGg.Taylor
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 130000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {w x t : ℂ} {r : Remaining}

theorem noSeven (rows : FieldRows h r) (g : FastGf.Seven h r O w x t) (labels : Chosen m r) : False := by
  have f := structure_of_seven g labels
  refine fifthConflict g f ?_ (FastGg.physical g labels rows)
  rw [f.ds,mul_div_cancel_right₀ _ f.sn]
  unfold axisX
  rw [Function.iterate_zero_apply,pow_one,neg_mul,mul_div_cancel₀ _ ((map_ne_zero _).mpr f.nw)]

theorem conflict (rows : FieldRows h r) (ends : EndsW0j h) (td : Spectrum0x.Tangent h r)
    (co : ConstantsIn O) (out : k h∉O) (ix : X h∈O) (nt : torque h∉O)
    {S : ValuationSubring K} (cs : ConstantsIn S) (s : StrongEnd h S) : False := by
  obtain ⟨_,_,_,g,l,_⟩ := FastGf.last_branch rows ends td co out ix nt cs s
  exact noSeven rows g l

theorem bounded (rows : FieldRows h r) (ends : EndsW0j h) (td : Spectrum0x.Tangent h r)
    (co : ConstantsIn O) (out : k h∉O) (ix : X h∈O)
    {S : ValuationSubring K} (cs : ConstantsIn S) (s : StrongEnd h S) : torque h∈O :=
  Classical.byContradiction fun nt=>conflict rows ends td co out ix nt cs s

end QSR.Integration.Ord.AxisField.Lower.FastGh
