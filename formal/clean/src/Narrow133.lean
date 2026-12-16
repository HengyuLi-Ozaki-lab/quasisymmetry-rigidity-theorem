import Finite133
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

def Narrow133 (O : ValuationSubring K) (E T G : K) : Prop :=
  ∃ (σ : K) (t g : ResidueField O),
    (σ=T ∨ σ=G) ∧ σ ≠ 0 ∧ Reduces O σ 0 ∧ Reduces O (T/σ) t ∧ Reduces O (G/σ) g ∧
    (t=1 ∨ g=1) ∧ Reduces O (E/σ) 0 ∧ Reduces O (E/σ^2) 0 ∧
    (g=0 ∨ t=0 ∨ g+2*t=0)

def Ends133 (O : ValuationSubring K) (i : ℂ) (a d u₁ z₂ γ : ResidueField O) :=
  let Z := big95 h i
  let J := little95 h i
  let ρ := Z/δ Z
  let E := ρ*Z/(2*realInclusion m.a)
  let T := ρ*δ J/J
  let V := ρ^2*δ^[2] Z/Z
  let F := ρ^3*δ^[3] Z/Z
  let G := realInclusion m.a*ρ/(2*(k h)⁻¹^2*J)
  let B := V+T+G
  let v := z₂/d^2
  let t := u₁/d
  let g := a*γ/(2*d)
  (v=0 ∧ t=0 ∧ g=0 ∧ Narrow133 O E T G) ∨
  (v=1 ∧ t=0 ∧ g= -1) ∨
  (v=0 ∧ g= -2*t ∧ t≠0 ∧ Reduces O ((B+T)/E) (t-2) ∧
    Reduces O ((G+2*T)/E) (t-4+5/t) ∧ Reduces O (V/E) (2-5/t) ∧ Reduces O (F/E) (-3))

def Surviving133 : Prop :=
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
      InChart103 h O i (putConstant co (m.a:ℂ)) d u₁ z₂ γ ∧
      Ends133 h O i (putConstant co (m.a:ℂ)) d u₁ z₂ γ


theorem narrow133 (rows : FieldRows h r) (sel : Selected80 h 4)
    (cp : Backed133 h r rowP131) (cm : Backed133 h r rowM131) (cn : Backed133 h r rowN131) :
    Surviving133 h r := by
  obtain ⟨O,co,w,v,η,i,b,d,u₁,z₂,u₂,γ,z₃,u₃,st,hw,hu,ind,g,vert,nx,sm,fast,size,
    chart,pt,pZ,pJ,sys,branches,drive,drifts,sol,nar,lift⟩ := measured_physical129 h r rows sel
  refine ⟨O,co,w,v,η,i,b,d,u₁,z₂,u₂,γ,z₃,u₃,st,hw,hu,ind,g,vert,nx,sm,fast,size,
    chart,pt,pZ,pJ,sys,branches,drive,drifts,sol,nar,?_⟩
  rcases lift with ⟨v0,t0,g0,_,cone,_⟩ | ok
  · refine .inl ⟨v0,t0,g0,?_⟩
    rcases cone.2 with dir | ⟨t,μ,ng,nμ,rx,rz,ry,_⟩
    · exact dir
    · exact False.elim (exclude133 h r cp cm cn rows st g hw hu nx sm chart pt drive drifts sol
        v0 t0 g0 t μ ng rx rz ry nμ)
  · exact .inr ok

end QSR.Integration.Ord.AxisField.Lower

