import Drive101
import HShift101
import GShift101
import HClock101
import GClock101
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


def Drifts101 (O : ValuationSubring K) (i : ℂ) (d u₁ z₂ u₂ : ResidueField O) :=
  let Z := big95 h i
  let J := little95 h i
  let ρ := Z/δ Z
  let E := ρ*Z/(2*realInclusion m.a)
  let T := ρ*δ J/J
  let V := ρ^2*δ^[2] Z/Z
  let U := ρ^2*δ^[2] J/J
  let F := ρ^3*δ^[3] Z/Z
  let L := ρ^3*δ^[3] J/J
  let g₀ := realInclusion m.a*ρ/(2*(k h)⁻¹^2*J)
  Reduces O ((F-L+V*T-U+g₀*V)/E) (-(4*(z₂/d^2)+5*(u₁/d)+2*(u₂/d^2)+1)) ∧
  Reduces O ((T*F+2*V*U+L)/E) ((4+3*(u₁/d))*(z₂/d^2))

theorem measured_drifts101 (rows : FieldRows h r) (sel : Selected80 h 4) :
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
      Choices99 h O η (putConstant co (m.a:ℂ)) d u₁ z₂ γ ∧ Drive100 h r O η i b d u₁ ∧
      Drifts101 h O i d u₁ z₂ u₂ := by
  obtain ⟨O,co,w,v,η,i,b,d,u₁,z₂,u₂,γ,z₃,u₃,st,hw,hu,ind,g,vert,nx,sm,fast,size,
    chart,pt,pZ,pJ,sys,branches,drive⟩ := measured_drift100 h r rows sel
  obtain ⟨lh,lg⟩ := thin_rows101 h r rows co st g hw hu nx sm size chart
  have hsmall := hshift101 h r chart pt
  have gsmall := gshift101 h r chart pt
  dsimp only at hsmall gsmall
  rw [neg_div,neg_mul] at hsmall gsmall
  have hfr := thin_read101 h r lh hsmall
  have gfr := thin_read101 h r lg gsmall
  exact ⟨O,co,w,v,η,i,b,d,u₁,z₂,u₂,γ,z₃,u₃,st,hw,hu,ind,g,vert,nx,sm,fast,size,
    chart,pt,pZ,pJ,sys,branches,drive,hclock101 h r st chart pt hfr,gclock101 h r chart gfr⟩

end QSR.Integration.Ord.AxisField.Lower

