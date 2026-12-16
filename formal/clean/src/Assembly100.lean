import Assembly99
import Clock100
import Shift100
import Drive100
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 10500000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


def Drive100 (O : ValuationSubring K) (η : K) (i : ℂ) (b d u₁ : ResidueField O) :=
  let ρ := big95 h i/δ (big95 h i)
  let E := ρ*big95 h i/(2*realInclusion m.a)
  Reduces O ((k h)⁻¹^2*η*(δ (δ (disc94 h r))+
      (k h)^2*realInclusion m.a*δ (left95 h))/disc94 h r) (2*(d+u₁)/b) ∧
  ρ≠0 ∧ E≠0 ∧ Reduces O E 0 ∧
  Reduces O ((ρ^2*δ (δ (disc94 h r))/disc94 h r+
      realInclusion m.a*ρ/(2*(k h)⁻¹^2*little95 h i))/E) (1+u₁/d)

theorem measured_drift100 (rows : FieldRows h r) (sel : Selected80 h 4) :
    ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v : ResidueField O) (η : K)
      (i : ℂ) (b d u₁ z₂ u₂ γ z₃ u₃ : ResidueField O),
      Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧ Reduces O (U h) v ∧
      (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
       AlgebraicIndependent ℂ ![w,v]) ∧ Tangent69 h O η ∧ Vertical71 h O η ∧
      X h ≠ 0 ∧ Reduces O (η/(k h)⁻¹^2) 0 ∧ Fast80 h O co η v 4 ∧
      Size94 h r O η ∧ Chart95 h r O co v η i b d ∧ Points96 h O η i u₁ z₂ u₂ γ ∧
      Reduces O (η^3*δ^[3] (big95 h i)/big95 h i) z₃ ∧
      Reduces O (η^3*δ^[3] (little95 h i)/little95 h i) u₃ ∧
      System98 (putConstant co (m.a:ℂ)) d u₁ z₂ u₂ γ z₃ u₃ ∧
      Choices99 h O η (putConstant co (m.a:ℂ)) d u₁ z₂ γ ∧ Drive100 h r O η i b d u₁ := by
  obtain ⟨O,co,w,v,η,i,b,d,u₁,z₂,u₂,γ,z₃,u₃,st,hw,hu,ind,g,vert,nx,sm,fast,size,
    chart,pt,pZ,pJ,sys,branches⟩ := measured_choices99 h r rows sel
  have small := drive_small100 h r rows co st g hw hu nx sm size chart
  obtain ⟨e,sh⟩ := shift100 h r st hw sm chart pt
  have fr := drift100 h r small sh
  obtain ⟨nr,ne,eq⟩ := clock100 h r st chart pt fr
  exact ⟨O,co,w,v,η,i,b,d,u₁,z₂,u₂,γ,z₃,u₃,st,hw,hu,ind,g,vert,nx,sm,fast,size,
    chart,pt,pZ,pJ,sys,branches,fr,nr,ne,e,eq⟩

end QSR.Integration.Ord.AxisField.Lower
