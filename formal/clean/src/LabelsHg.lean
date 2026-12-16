import LabelTf
import ReadJHg
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastTc
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGe FastGf
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 120000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w x t : ℂ}
variable {r : Remaining}

theorem cfgK (s : Seven h r O w x t) (rows : FieldRows h r) :
    1675570575000*(m.b*r.K₀)=433568133360*tbB m r + 5025887874075*(m.b*m.lam)+557642816282 := by
  have b := s.st.base
  have mt := as_member s.st.rt
  have a := rowR_small r rows b mt
  have d := rowH_small r rows b mt
  have j := rowJ_small r rows b mt
  have f := rowG_small r rows b mt
  have sm := (seven_labels s rows).2
  obtain ⟨g,e,z,v,_⟩ := s.tangent.full s.shear s.scale sm
  have ok := fixSevenunit s g e v z
  have J := readSevenUnitJHg r g s.nw ok s.e j
  have R := readSevenUnitR r g s.nw ok s.e a
  have H := readSevenUnitH r g s.nw ok s.e d
  have G := readSevenUnitG r g s.nw ok s.e f
  have ez : 1675570575000*cc m r w=433568133360*cb m r w + 5025887874075*cl m w+557642816282 := by
    linear_combination 2000*(2760460248*cb m r w-861733695*cl m w-6257863162)*R/3
      +8200*(92768640*cb m r w-29714955*cl m w-372341296)*H/3
      +3010147840000*J/9-1014270464000*G/3
  rw [s.extra.1,s.norms.2.2.1,s.norms.2.2.2] at ez
  exact_mod_cast ez

end QSR.Integration.Ord.AxisField.Lower.FastTc
