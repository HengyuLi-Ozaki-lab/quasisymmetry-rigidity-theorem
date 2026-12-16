import Assembly97
import H98
import G98
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 10500000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


def System98 {F : Type} [Field F] (a d u₁ z₂ u₂ γ z₃ u₃ : F) :=
  2*(z₂+2*d*u₁+u₂)+a*d*γ=0 ∧
  2*(z₃-u₃+z₂*u₁-d*u₂)+a*γ*z₂=0 ∧
  d*u₃+z₃*u₁+2*z₂*u₂=0

theorem measured_system98 (rows : FieldRows h r) (sel : Selected80 h 4) :
    ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v : ResidueField O) (η : K)
      (i : ℂ) (b d u₁ z₂ u₂ γ z₃ u₃ : ResidueField O),
      Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧ Reduces O (U h) v ∧
      (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
       AlgebraicIndependent ℂ ![w,v]) ∧ Tangent69 h O η ∧ Vertical71 h O η ∧
      X h ≠ 0 ∧ Reduces O (η/(k h)⁻¹^2) 0 ∧ Fast80 h O co η v 4 ∧
      Size94 h r O η ∧ Chart95 h r O co v η i b d ∧ Points96 h O η i u₁ z₂ u₂ γ ∧
      Reduces O (η^3*δ^[3] (big95 h i)/big95 h i) z₃ ∧
      Reduces O (η^3*δ^[3] (little95 h i)/little95 h i) u₃ ∧
      System98 (putConstant co (m.a:ℂ)) d u₁ z₂ u₂ γ z₃ u₃ := by
  obtain ⟨O,co,w,v,η,i,b,d,u₁,z₂,u₂,γ,st,hw,hu,ind,g,vert,nx,sm,fast,size,chart,pt,P⟩ :=
    measured_phase96 h r rows sel
  obtain ⟨lh,lg⟩ := heads97 h r rows co st g hw hu nx sm size chart
  have data := chart
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,jets,jetsJ,_⟩ := data
  have takeRed (x : K) (hx : x ∈ O) : ∃ a, Reduces O x a :=
    ⟨_,Reduces.self (⟨_,hx⟩:O)⟩
  obtain ⟨z₃,pZ⟩ := takeRed _ (jets 3)
  obtain ⟨u₃,pJ⟩ := takeRed _ (jetsJ 3)
  exact ⟨O,co,w,v,η,i,b,d,u₁,z₂,u₂,γ,z₃,u₃,st,hw,hu,ind,g,vert,nx,sm,fast,size,
    chart,pt,pZ,pJ,P,h98 h r chart pt pZ pJ lh,g98 h r chart pt pZ pJ lg⟩

end QSR.Integration.Ord.AxisField.Lower
