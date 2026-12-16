import RichTP
import Comb0TP
import Comb1TP
import GlobalTN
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
namespace CommonTP
open FaceZ





open Time0s Time0t EndW0r CommonTB CommonTL CommonTM Bound0y
variable {r : Remaining} {χ : ℂ}

theorem closed0 (s : Site h r O (-9)) (rows : FieldRows h r)
    (z : tag m r=(52/9)) : GF0 m r (beta m r (-9)) := by
  letI : CharZero (ResidueField O) := s.co.characteristic
  let φ := (putConstant s.co).comp Complex.ofRealHom
  have profile := congrArg φ (CommonTD.xcoef m r)
  simp only [z,map_mul,map_sub,map_add,map_ofNat,map_div₀,map_neg,map_zero] at profile
  obtain ⟨g,v,o,f,y⟩ := rich s rows
  have e : putConstant s.co (-9)=(-9) := by
    simp only [map_div₀,map_ofNat,map_neg]
  rw [e] at g v o f y
  have na := (map_ne_zero φ).mpr m.a_ne
  obtain ⟨y1,y2,y3⟩ := hinge0 na profile g v o f y
  refine ⟨?_,?_,?_⟩
  · apply φ.injective
    simp only [polyH0,map_mul,map_pow,map_sub,map_add,map_neg,map_ofNat,map_zero]
    exact y1
  · apply φ.injective
    simp only [polyG0,map_mul,map_pow,map_sub,map_add,map_neg,map_ofNat,map_zero]
    exact y2
  · apply φ.injective
    simp only [polyF0,map_mul,map_pow,map_sub,map_add,map_neg,map_ofNat,map_zero]
    exact y3

theorem read0 (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (co : ConstantsIn O) (ik : k h∉O) (iw : W h∉O) (ix : X h/k h∈O)
    (xi : tag m r=(52/9)) : ∃ t : ℝ, GF0 m r t := by
  have z : Label (-9) (tag m r:ℂ) :=
    Or.inl ⟨rfl,by rw [xi];norm_num⟩
  exact ⟨_,closed0 (CommonTN.at_pole r rows ends z co ik iw ix) rows xi⟩

theorem closed1 (s : Site h r O (583/5)) (rows : FieldRows h r)
    (z : tag m r=(-7796/583)) : GF1 m r (beta m r (583/5)) := by
  letI : CharZero (ResidueField O) := s.co.characteristic
  let φ := (putConstant s.co).comp Complex.ofRealHom
  have profile := congrArg φ (CommonTD.xcoef m r)
  simp only [z,map_mul,map_sub,map_add,map_ofNat,map_div₀,map_neg,map_zero] at profile
  obtain ⟨g,v,o,f,y⟩ := rich s rows
  have e : putConstant s.co (583/5)=(583/5) := by
    simp only [map_div₀,map_ofNat,map_neg]
  rw [e] at g v o f y
  have na := (map_ne_zero φ).mpr m.a_ne
  obtain ⟨y1,y2,y3⟩ := hinge1 na profile g v o f y
  refine ⟨?_,?_,?_⟩
  · apply φ.injective
    simp only [polyH1,map_mul,map_pow,map_sub,map_add,map_neg,map_ofNat,map_zero]
    exact y1
  · apply φ.injective
    simp only [polyG1,map_mul,map_pow,map_sub,map_add,map_neg,map_ofNat,map_zero]
    exact y2
  · apply φ.injective
    simp only [polyF1,map_mul,map_pow,map_sub,map_add,map_neg,map_ofNat,map_zero]
    exact y3

theorem read1 (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (co : ConstantsIn O) (ik : k h∉O) (iw : W h∉O) (ix : X h/k h∈O)
    (xi : tag m r=(-7796/583)) : ∃ t : ℝ, GF1 m r t := by
  have z : Label (583/5) (tag m r:ℂ) :=
    Or.inr ⟨rfl,by rw [xi];norm_num⟩
  exact ⟨_,closed1 (CommonTN.at_pole r rows ends z co ik iw ix) rows xi⟩

end CommonTP
end QSR.Integration.Ord.AxisField.Lower
