import Assembly102
import Narrow103
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 36000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


def InChart103 (O : ValuationSubring K) (i : ℂ) (a d u₁ z₂ γ : ResidueField O) :=
  let Z := big95 h i
  let J := little95 h i
  let ρ := Z/δ Z
  let E := ρ*Z/(2*realInclusion m.a)
  let T := ρ*δ J/J
  let V := ρ^2*δ^[2] Z/Z
  let G := realInclusion m.a*ρ/(2*(k h)⁻¹^2*J)
  let t := u₁/d
  let v := z₂/d^2
  let g := a*γ/(2*d)
  Reduces O (G*(V-1)*(V+T+G+T)/E) (next103 v (v+t+g) t g) ∧ Narrow103 v t g

theorem in_chart103 {co : ConstantsIn O} {i : ℂ} {v b d u₁ z₂ u₂ γ : ResidueField O}
    (g : Tangent69 h O η)
    (chart : Chart95 h r O co v η i b d) (pt : Points96 h O η i u₁ z₂ u₂ γ)
    (branches : Choices99 h O η (putConstant co (m.a:ℂ)) d u₁ z₂ γ)
    (drive : Drive100 h r O η i b d u₁)
    (sol : InChart102 h O i (putConstant co (m.a:ℂ)) d u₁ z₂ γ) :
    InChart103 h O i (putConstant co (m.a:ℂ)) d u₁ z₂ γ := by
  have nd := chart.2.2.2.2.1
  obtain ⟨_,_,ne,_⟩ := drive
  obtain ⟨_,me,mt,mv,_,mg⟩ := memory102 h r chart
  obtain ⟨scale,nt,nv,_,ng,_⟩ := lifts102 h r chart pt
  have de := (rates102 h r chart).1
  obtain ⟨dt,db,dg,_,_,alt⟩ := branches
  have gh := diff103 h co g nd scale ne de nv nt ng me mv mt mg dt db dg sol
  exact ⟨gh,narrow103 h co g nd scale ne de nv nt ng me mv mt mg sol gh alt⟩

theorem measured_narrow103 (rows : FieldRows h r) (sel : Selected80 h 4) :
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
      Drifts101 h O i d u₁ z₂ u₂ ∧ InChart102 h O i (putConstant co (m.a:ℂ)) d u₁ z₂ γ ∧
      InChart103 h O i (putConstant co (m.a:ℂ)) d u₁ z₂ γ := by
  obtain ⟨O,co,w,v,η,i,b,d,u₁,z₂,u₂,γ,z₃,u₃,st,hw,hu,ind,g,vert,nx,sm,fast,size,
    chart,pt,pZ,pJ,sys,branches,drive,drifts,sol⟩ := measured_flow102 h r rows sel
  exact ⟨O,co,w,v,η,i,b,d,u₁,z₂,u₂,γ,z₃,u₃,st,hw,hu,ind,g,vert,nx,sm,fast,size,
    chart,pt,pZ,pJ,sys,branches,drive,drifts,sol,
    in_chart103 h r g chart pt branches drive sol⟩

end QSR.Integration.Ord.AxisField.Lower

