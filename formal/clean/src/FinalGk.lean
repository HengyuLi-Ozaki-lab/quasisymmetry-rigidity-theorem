import BalanceGk
import TrackRGj
import JoinHGj
import JoinJGj
import AdvanceZGj
import AdvanceXGj
import AdvanceTGj
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGk
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf FastGe
open FastGg.Taylor (Params Curve Frame Near Tilt Drift Small View point)
open FastGj (phase0 phase3 phase4 phase5 phase6 phase7 phase8 phase9 phase10 phase11 phase12 phase13 phase14 guide force fault2 fault3 fault4 fault5)
open FastGi (Run)
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 170000000
set_option maxRecDepth 155000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s Z : K} {q : Params} {Xv Tv : ℕ → K} {p : Probe h O}
variable {d w U V J N A1 A2 A3 A4 A5 : ℂ}

open FastGg (seriesVec)
open FastGi (unitR unitH unitJ)

theorem identities (f : Frame O s (point q s)) : Identities O s q := by
  refine ⟨?_,FastGj.residualH f,?_,?_,FastGj.moveX0 f,FastGj.moveX1 f,
    FastGj.moveX2 f,FastGj.moveX3 f,FastGj.moveT0 f,FastGj.moveT1 f,FastGj.moveT2 f,FastGj.moveT3 f⟩
  · have h := FastGj.residualR f
    rw [Curve.mono_eq,fault3.frozen q s fixed3] at h
    exact h
  · have h := FastGj.residualJ f
    rw [Curve.mono_eq,Curve.mono_eq,fault4.frozen q s fixed4,fault5.frozen q s fixed5] at h
    exact h
  · have h := FastGj.moveZ f
    have z : phase0.atK q s=s := FastGj.initial q s
    rw [Curve.mono_eq,fault2.frozen q s fixed2,z,force_eq] at h
    exact h

variable {r : Remaining}
theorem conflict (rows : FieldRows h r) (ends : EndsW0j h) (td : Spectrum0x.Tangent h r)
    (co : ConstantsIn O) (out : k h∉O) (ix : X h∈O) (it : torque h∈O)
    {S : ValuationSubring K} (cs : ConstantsIn S) (s : StrongEnd h S) : False := by
  obtain ⟨_,_,_,_,_,_,_,f,u⟩ := FastGi.realized rows ends td co out ix it cs s
  exact close f u (identities f.frame)

end QSR.Integration.Ord.AxisField.Lower.FastGk
