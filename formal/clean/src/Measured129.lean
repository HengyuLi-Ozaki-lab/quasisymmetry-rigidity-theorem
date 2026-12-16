import Physical129
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 34000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


def Cases129 (O : ValuationSubring K) (i : ℂ) (ρ Z T V G E F : K) (t v g : ResidueField O) :=
  let B := V+T+G
  (v=0 ∧ t=0 ∧ g=0 ∧ Test112 O E T G ∧ Cone123 O E T G ∧
    (∀ (t μ : ResidueField O), G ≠ 0 → Reduces O (T/G) t → Reduces O (E/G) 0 →
      Reduces O (G^2/E) μ → μ ≠ 0 →
      Reduces O (ρ*δ (pol124 (T/G) (G^2/E))/G) (speed124 t μ) ∧
      ¬ Reduces O (pol124 (T/G) (G^2/E)/G) (lift124 t μ) ∧
      ¬ Reduces O (ρ*δ (test126 G (T/G) (G^2/E) (E/G^2))/G^2) (expected126 t μ) ∧
      ¬ Expansion128 h O ρ G Z (test126 G (T/G) (G^2/E) (E/G^2)) t μ ∧
      Regular129 h O ρ G (correct129 h r i (T/G) (E/G^2)) ∧
      ¬ Reduces O (defect129 G Z (test126 G (T/G) (G^2/E) (E/G^2)) (T/G) (E/G^2)
        (correct129 h r i (T/G) (E/G^2))/G^2) 0)) ∨
  (v=1 ∧ t=0 ∧ g= -1) ∨
  (v=0 ∧ g= -2*t ∧ t≠0 ∧ Reduces O ((B+T)/E) (t-2) ∧
    Reduces O ((G+2*T)/E) (t-4+5/t) ∧ Reduces O (V/E) (2-5/t) ∧ Reduces O (F/E) (-3))

def InChart129 (O : ValuationSubring K) (i : ℂ) (a d u₁ z₂ γ : ResidueField O) :=
  let Z := big95 h i
  let J := little95 h i
  let ρ := Z/δ Z
  let E := ρ*Z/(2*realInclusion m.a)
  let T := ρ*δ J/J
  let V := ρ^2*δ^[2] Z/Z
  let F := ρ^3*δ^[3] Z/Z
  let G := realInclusion m.a*ρ/(2*(k h)⁻¹^2*J)
  Cases129 h r O i ρ Z T V G E F (u₁/d) (z₂/d^2) (a*γ/(2*d))

def Physical129 : Prop :=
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
      InChart129 h r O i (putConstant co (m.a:ℂ)) d u₁ z₂ γ

theorem measured_physical129 (rows : FieldRows h r) (sel : Selected80 h 4) :
    Physical129 h r := by
  obtain ⟨O,co,w,v,η,i,b,d,u₁,z₂,u₂,γ,z₃,u₃,st,hw,hu,ind,g,vert,nx,sm,fast,size,
    chart,pt,pZ,pJ,sys,branches,drive,drifts,sol,nar,lift⟩ := measured_lift128 h r rows sel
  refine ⟨O,co,w,v,η,i,b,d,u₁,z₂,u₂,γ,z₃,u₃,st,hw,hu,ind,g,vert,nx,sm,fast,size,
    chart,pt,pZ,pJ,sys,branches,drive,drifts,sol,nar,?_⟩
  rcases lift with ⟨v0,t0,g0,test,cone,old⟩ | ok
  · refine .inl ⟨v0,t0,g0,test,cone,?_⟩
    intro t μ ng rx rz ry nu
    have keep := old t μ ng rx rz ry nu
    exact ⟨keep.1,keep.2.1,keep.2.2.1,keep.2.2.2,physical129 h r rows st g hw hu nx sm chart pt drive drifts sol v0 t0 g0
      t μ ng rx rz ry nu⟩
  · exact .inr ok

end QSR.Integration.Ord.AxisField.Lower

