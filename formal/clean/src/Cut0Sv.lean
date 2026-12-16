import Input0Sv
import Raw0Sv
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.SieveSv
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGc ShearGd
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 550000000
set_option maxRecDepth 240000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {κ ι : ResidueField O}

theorem raw0_check : ShearGc.test (1,1) (1,1) 5 5
    ((runCode raw0).plus input0.neg)=true := by decide +kernel

theorem raw0_small (r : Remaining) (rows : FieldRows h r)
    (g : Chart h O e κ) (mt : e*torque h ∈ O) :
    Reduces O (e^5*readW0q h r raw0) 0 := by
  have frame := ShearGc.physical (t:=1) r g (1,1) (1,1) g.te (.inr ⟨rfl,rfl⟩)
    (mul_one _).symm (by simpa only [zpow_one,mul_one] using as_member g.hx)
    (by simpa only [zpow_one,mul_one] using mt)
  simpa only [one_pow,mul_one] using
    read_head r frame (input0_correct r rows) 5 5 raw0 raw0_check

end QSR.Integration.Ord.AxisField.Lower.SieveSv
