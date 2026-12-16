import Ban134
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

def Narrow134 (O : ValuationSubring K) (E T G : K) : Prop :=
  ∃ (σ : K) (t g : ResidueField O),
    (σ=T ∨ σ=G) ∧ σ ≠ 0 ∧ Reduces O σ 0 ∧ Reduces O (T/σ) t ∧ Reduces O (G/σ) g ∧
    (t=1 ∨ g=1) ∧ Reduces O (E/σ) 0 ∧ Reduces O (E/σ^2) 0 ∧
    (g=0 ∨ g+2*t=0)

def Ends134 (O : ValuationSubring K) (i : ℂ) (a d u₁ z₂ γ : ResidueField O) :=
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
  (v=0 ∧ t=0 ∧ g=0 ∧ Narrow134 O E T G) ∨
  (v=1 ∧ t=0 ∧ g= -1) ∨
  (v=0 ∧ g= -2*t ∧ t≠0 ∧ Reduces O ((B+T)/E) (t-2) ∧
    Reduces O ((G+2*T)/E) (t-4+5/t) ∧ Reduces O (V/E) (2-5/t) ∧ Reduces O (F/E) (-3))

def Surviving134 : Prop :=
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
      Ends134 h O i (putConstant co (m.a:ℂ)) d u₁ z₂ γ


theorem narrow134 (rows : FieldRows h r) (sel : Selected80 h 4) : Surviving134 h r := by
  obtain ⟨O,co,w,v,η,i,b,d,u₁,z₂,u₂,γ,z₃,u₃,st,hw,hu,ind,g,vert,nx,sm,fast,size,
    chart,pt,pZ,pJ,sys,branches,drive,drifts,sol,nar,lift⟩ := measured133 h r rows sel
  refine ⟨O,co,w,v,η,i,b,d,u₁,z₂,u₂,γ,z₃,u₃,st,hw,hu,ind,g,vert,nx,sm,fast,size,
    chart,pt,pZ,pJ,sys,branches,drive,drifts,sol,nar,?_⟩
  rcases lift with ⟨v0,t0,g0,σ,t,y,dir,ns,rs,rt,ry,unit,re,rz,edge⟩ | ok
  · refine .inl ⟨v0,t0,g0,σ,t,y,dir,ns,rs,rt,ry,unit,re,rz,?_⟩
    rcases edge with y0 | tx | last
    · exact .inl y0
    · rw [tx] at rt
      rcases dir with a|a
      · rw [← a,div_self ns] at rt
        exact False.elim (one_ne_zero ((Reduces.one O).unique rt))
      · rw [a] at ns rt rz
        exact False.elim (ban134 h r rows st g hw hu nx sm chart pt drive drifts sol v0 t0 g0 ns rt rz)
    · exact .inr last
  · exact .inr ok

end QSR.Integration.Ord.AxisField.Lower


namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase

theorem witness_four134 (w : Witness80 4) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
    FieldRows h r ∧ Selected80 h 4 ∧ Surviving134 h r := by
  obtain ⟨Ω,B,p,ψ,u,dom,eq,qs,m,r,h,sec,rows,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,sel⟩ := w
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,narrow134 h r rows sel⟩

end QSR.Integration


