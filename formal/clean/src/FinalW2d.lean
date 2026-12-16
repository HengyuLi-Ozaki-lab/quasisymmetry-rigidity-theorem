import AnchorW2d
import Diff2W2d
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 54000


variable {F : Type} [Field F] {a z r p c q e Q E : F}
theorem fourthW2d (nr : r≠0) (ec : r*e=ecW2d r p c q)
    (qc : (1+r)*Q=qcW2d r p c q)
    (root : row0W2d r p c q=0) (d : derivative2W2d r p c q e Q=0) :
    row3W2d r p c q=0 := by
  have k : r*(1+r)*derivative2W2d r p c q e Q = r*row3W2d r p c q+
      quotient2W2d r p c q*row0W2d r p c q+
      (1+r)*dc2W2d r p c q*(r*e-ecW2d r p c q)+
      r*dq2W2d r p c q*((1+r)*Q-qcW2d r p c q) := by
    unfold quotient2W2d derivative2W2d row3W2d row0W2d dc2W2d dq2W2d ecW2d qcW2d
    ring
  rw [d,ec,qc,root] at k
  apply mul_left_cancel₀ nr
  linear_combination -k


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m)

def FourRowsW2d : Prop :=
  ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v t p c q e Q E : ResidueField O),
    Tangent69 h O (X h)⁻¹ ∧ Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧
    Reduces O (U h) v ∧
    (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
     AlgebraicIndependent ℂ ![w,v]) ∧ BaseW2b h O co v t p c q e Q E ∧
    (c≠p →
      letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
      let a := putConstant co (m.a:ℂ)
      let r := (t*v)^2/a^2
      Transcendental ℂ r ∧ r≠0 ∧ 1+r≠0 ∧
      Pair74 h O (X h)⁻¹ 1 r (2*r*(c-p)) ∧
      r*e=ecW2d r p c q ∧ (1+r)*Q=qcW2d r p c q ∧
      row0W2d r p c q=0 ∧ row1W2d r p c q=0 ∧ row2W2d r p c q=0 ∧ row3W2d r p c q=0 ∧
      (p+r*c=0 → r*(c^2+4*c+2)=2 ∧ e= -c*(c+2) ∧ q=r*c*(2-c-2*r*c)))

theorem measured_fourW2d (input : ThreeRowsW2d h) : FourRowsW2d h := by
  obtain ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,ind,f,obs⟩ := input
  refine ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,ind,f,?_⟩
  intro mv
  obtain ⟨cfg,dq,_,_,_,_,_,_⟩ := f
  obtain ⟨tr,nr,nn,dr,dc,qc,ff,lf,rf,cond⟩ := obs mv
  have d := d2W2d co dr cfg.1.dp cfg.1.dc dq g rf
  exact ⟨tr,nr,nn,dr,dc,qc,ff,lf,rf,fourthW2d nr dc qc ff d,cond⟩


end QSR.Integration.Ord.AxisField.Lower


namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase

theorem witness_fourW2d (w : Witness80 2) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
    FieldRows h r ∧ Selected80 h 2 ∧ FourRowsW2d h := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,s⟩ := witness_threeW2d w
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,measured_fourW2d h s⟩

end QSR.Integration
