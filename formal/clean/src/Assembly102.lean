import Assembly101
import Solve102
import Rates102
import Memory102
import Lifts102
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 36000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


def InChart102 (O : ValuationSubring K) (i : ℂ) (a d u₁ z₂ γ : ResidueField O) :=
  let Z := big95 h i
  let J := little95 h i
  let ρ := Z/δ Z
  let E := ρ*Z/(2*realInclusion m.a)
  let T := ρ*δ J/J
  let V := ρ^2*δ^[2] Z/Z
  let G := realInclusion m.a*ρ/(2*(k h)⁻¹^2*J)
  Solved102 O ρ E T V G (u₁/d) (z₂/d^2) (a*γ/(2*d))

theorem in_chart102 {co : ConstantsIn O} {i : ℂ} {v b d u₁ z₂ u₂ γ z₃ u₃ : ResidueField O}
    (g : Tangent69 h O η)
    (chart : Chart95 h r O co v η i b d) (pt : Points96 h O η i u₁ z₂ u₂ γ)
    (sys : System98 (putConstant co (m.a:ℂ)) d u₁ z₂ u₂ γ z₃ u₃)
    (branches : Choices99 h O η (putConstant co (m.a:ℂ)) d u₁ z₂ γ)
    (drive : Drive100 h r O η i b d u₁)
    (drifts : Drifts101 h O i d u₁ z₂ u₂) :
    InChart102 h O i (putConstant co (m.a:ℂ)) d u₁ z₂ γ := by
  letI : CharZero (ResidueField O) := co.characteristic
  have nd := chart.2.2.2.2.1
  have p0 : z₂/d^2+2*(u₁/d)+u₂/d^2+putConstant co (m.a:ℂ)*γ/(2*d)=0 := by
    field_simp [nd]
    linear_combination d^4*sys.1
  obtain ⟨_,_,ne,_,p⟩ := drive
  obtain ⟨q,f⟩ := drifts
  obtain ⟨_,me,mt,mv,mu,mg⟩ := memory102 h r chart
  obtain ⟨scale,nt,nv,_,ng,nc⟩ := lifts102 h r chart pt
  obtain ⟨de,dt,dv,du,dg,praw⟩ := rates102 h r chart
  rw [praw] at p
  have one : Pair74 h O η 1 1 0 := by
    simpa only [map_one] using Pair74.cst (h:=h) (η:=η) co 1
  have pair := one.add branches.1
  rw [zero_add] at pair
  have dp := transport102 h g nd scale ne de nv (pmem102 h mt mv mu mg me) p pair
  exact solve102 nt nv ng nc ne dt dv du dg p q f dp p0

theorem measured_flow102 (rows : FieldRows h r) (sel : Selected80 h 4) :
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
      Drifts101 h O i d u₁ z₂ u₂ ∧ InChart102 h O i (putConstant co (m.a:ℂ)) d u₁ z₂ γ := by
  obtain ⟨O,co,w,v,η,i,b,d,u₁,z₂,u₂,γ,z₃,u₃,st,hw,hu,ind,g,vert,nx,sm,fast,size,
    chart,pt,pZ,pJ,sys,branches,drive,drifts⟩ := measured_drifts101 h r rows sel
  exact ⟨O,co,w,v,η,i,b,d,u₁,z₂,u₂,γ,z₃,u₃,st,hw,hu,ind,g,vert,nx,sm,fast,size,
    chart,pt,pZ,pJ,sys,branches,drive,drifts,
    in_chart102 h r g chart pt sys branches drive drifts⟩

end QSR.Integration.Ord.AxisField.Lower

