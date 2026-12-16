import ExtraG109
import ExtraPH109
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 63000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

variable {σ : K}

theorem all109 {co : ConstantsIn O} {v b d w : ResidueField O} {i : ℂ}
    (rows : FieldRows h r) (st : Reduces O (k h)⁻¹ 0) (tan : Tangent69 h O η)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nx : X h ≠ 0) (sm : Reduces O (η/(k h)⁻¹^2) 0)
    (chart : Chart95 h r O co v η i b d)
    (nd : η/((k h)⁻¹^4*disc94 h r)/σ ∈ O) :
    Small106 h r O η σ 1 (read55 h r topP106+read55 h r lowP109) ∧
    Small106 h r O η σ 2 (read55 h r topH106+read55 h r lowH109) ∧
    Small106 h r O η σ 3 (read55 h r topG106+read55 h r lowG109) := by
  have nb := chart.2.2.1
  have hb := chart.2.2.2.2.2.1
  have slots := slots81 h r co st tan hw hu nx hb nb
  have add (x y : Term55) : read55 h r (.add x y)=read55 h r x+read55 h r y := rfl
  have sub (x y : Term55) : read55 h r (.sub x y)=read55 h r x-read55 h r y := rfl
  obtain ⟨zh,zg⟩ := raw101 h r rows
  refine ⟨?_,?_,?_⟩
  · have lo := low81 h r co st sm slots 6 0 rem100 rem_test100
    apply small_raw106 h r 0 nd lo
    rw [rem100,sub,sub,sub,(rows84 h r rows).1,topP106,lowP109,add]
    change 0 - read55 h r drive100 - read55 h r (.mul outer100 (pair97 false 0 0)) -
      read55 h r (.mul area100 (pair97 true 0 1)) = _
    ring
  · have lo := low81 h r co st sm slots 6 1
      (.sub (.sub raw101H (.add face97H diffH101)) rest101H) test101H
    apply small_raw106 h r 1 nd lo
    rw [sub,sub,zh]
    simp only [topH106,lowH109,rest101H,add]
    ring
  · have lo := low81 h r co st sm slots 6 2
      (.sub (.sub raw101G (.add face97G diffG101)) rest101G) test101G
    apply small_raw106 h r 2 nd lo
    rw [sub,sub,zg]
    simp only [topG106,lowG109,rest101G,add]
    ring

end QSR.Integration.Ord.AxisField.Lower


